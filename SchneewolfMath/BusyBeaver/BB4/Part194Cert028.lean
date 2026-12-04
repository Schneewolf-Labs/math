import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part194
noncomputable def c3045M : Machine 4 := unpackMachine4 843655597
noncomputable def c3045tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x38c3f2f0fc803f2cc3f40032c0fcb00f10c0c400f130ff0003000ff303fcf0ff030fd
noncomputable def c3045tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcff3ceccf38f3cef033800cec0338c0ce0cf380ff3
noncomputable def c3045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c3045tl c3045tr
noncomputable def c3045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3045t⟩
theorem c3045tl_closed : every (GhostNGram.checkLocal c3045M c3045S 2) c3045tl.values = true := by
  decide +kernel
theorem c3045tr_closed : every (GhostNGram.checkLocal c3045M c3045S 2) c3045tr.values = true := by
  decide +kernel
theorem c3045t_closed : every (GhostNGram.checkLocal c3045M c3045S 2) c3045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c3045tl c3045tr (by decide +kernel) c3045tl_closed c3045tr_closed
noncomputable def c3045 : VerifiedNonhalting4 := ⟨c3045M,
  GhostNGram.check_neverHalts c3045M c3045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3045t_closed)⟩
noncomputable def c3046M : Machine 4 := unpackMachine4 875655597
noncomputable def c3046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83f3f3fbc3e33f8ffef0c8cfd3ff7c3100c03fc03c43f2
noncomputable def c3046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3046t⟩
theorem c3046t_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046t.values = true := by
  decide +kernel
noncomputable def c3046 : VerifiedNonhalting4 := ⟨c3046M,
  GhostNGram.check_neverHalts c3046M c3046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3046t_closed)⟩
noncomputable def c3047M : Machine 4 := unpackMachine4 3458055597
noncomputable def c3047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f40f10fc4ff000c0cf00fc03fc
noncomputable def c3047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3f3333cffd33f43fdcff43f2
noncomputable def c3047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3047tl c3047tr
noncomputable def c3047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3047t⟩
theorem c3047tl_closed : every (GhostNGram.checkLocal c3047M c3047S 1) c3047tl.values = true := by
  decide +kernel
theorem c3047tr_closed : every (GhostNGram.checkLocal c3047M c3047S 1) c3047tr.values = true := by
  decide +kernel
theorem c3047t_closed : every (GhostNGram.checkLocal c3047M c3047S 1) c3047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3047tl c3047tr (by decide +kernel) c3047tl_closed c3047tr_closed
noncomputable def c3047 : VerifiedNonhalting4 := ⟨c3047M,
  GhostNGram.check_neverHalts c3047M c3047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3047t_closed)⟩
noncomputable def c3048M : Machine 4 := unpackMachine4 14978055597
noncomputable def c3048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff3ff43f20fcfffc03c7cfc00c3c3c0ff0cfd
noncomputable def c3048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3048t⟩
theorem c3048t_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048t.values = true := by
  decide +kernel
noncomputable def c3048 : VerifiedNonhalting4 := ⟨c3048M,
  GhostNGram.check_neverHalts c3048M c3048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3048t_closed)⟩
noncomputable def c3049M : Machine 4 := unpackMachine4 16258055597
noncomputable def c3049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0fc8ffdfff43f333f40f1f0f43fc00c0cfc3ff3cfd
noncomputable def c3049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3049t⟩
theorem c3049t_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049t.values = true := by
  decide +kernel
noncomputable def c3049 : VerifiedNonhalting4 := ⟨c3049M,
  GhostNGram.check_neverHalts c3049M c3049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3049t_closed)⟩
noncomputable def c3050M : Machine 4 := unpackMachine4 1285271297
noncomputable def c3050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0fc83ce03c40300330cfd
noncomputable def c3050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3050t⟩
theorem c3050t_closed : every (GhostNGram.checkLocal c3050M c3050S 1) c3050t.values = true := by
  decide +kernel
noncomputable def c3050 : VerifiedNonhalting4 := ⟨c3050M,
  GhostNGram.check_neverHalts c3050M c3050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3050t_closed)⟩
noncomputable def c3051M : Machine 4 := unpackMachine4 7685271297
noncomputable def c3051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0fc83ce03c40300330cfd
noncomputable def c3051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3051t⟩
theorem c3051t_closed : every (GhostNGram.checkLocal c3051M c3051S 1) c3051t.values = true := by
  decide +kernel
noncomputable def c3051 : VerifiedNonhalting4 := ⟨c3051M,
  GhostNGram.check_neverHalts c3051M c3051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3051t_closed)⟩
noncomputable def c3052M : Machine 4 := unpackMachine4 14085271297
noncomputable def c3052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f43f20f380f100c0c3003300fd
noncomputable def c3052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3052t⟩
theorem c3052t_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052t.values = true := by
  decide +kernel
noncomputable def c3052 : VerifiedNonhalting4 := ⟨c3052M,
  GhostNGram.check_neverHalts c3052M c3052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3052t_closed)⟩
noncomputable def c3053M : Machine 4 := unpackMachine4 20485271297
noncomputable def c3053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0f38ffd0fc803f0fc43cc03c43f000c00f00330cfd
noncomputable def c3053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3053t⟩
theorem c3053t_closed : every (GhostNGram.checkLocal c3053M c3053S 1) c3053t.values = true := by
  decide +kernel
noncomputable def c3053 : VerifiedNonhalting4 := ⟨c3053M,
  GhostNGram.check_neverHalts c3053M c3053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3053t_closed)⟩
noncomputable def c3054M : Machine 4 := unpackMachine4 21765271297
noncomputable def c3054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0fc83ce03c40300330cfd
noncomputable def c3054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3054t⟩
theorem c3054t_closed : every (GhostNGram.checkLocal c3054M c3054S 1) c3054t.values = true := by
  decide +kernel
noncomputable def c3054 : VerifiedNonhalting4 := ⟨c3054M,
  GhostNGram.check_neverHalts c3054M c3054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3054t_closed)⟩
noncomputable def c3055M : Machine 4 := unpackMachine4 1285271497
noncomputable def c3055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f33f43f20f380f100c303003f0cf1
noncomputable def c3055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3055t⟩
theorem c3055t_closed : every (GhostNGram.checkLocal c3055M c3055S 1) c3055t.values = true := by
  decide +kernel
noncomputable def c3055 : VerifiedNonhalting4 := ⟨c3055M,
  GhostNGram.check_neverHalts c3055M c3055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3055t_closed)⟩
noncomputable def c3056M : Machine 4 := unpackMachine4 10245271497
noncomputable def c3056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00e0f38cfd00c00fc03c43f2
noncomputable def c3056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3056t⟩
theorem c3056t_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056t.values = true := by
  decide +kernel
noncomputable def c3056 : VerifiedNonhalting4 := ⟨c3056M,
  GhostNGram.check_neverHalts c3056M c3056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3056t_closed)⟩
noncomputable def c3057M : Machine 4 := unpackMachine4 14085271497
noncomputable def c3057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3f20f380f100c3c3003f0cfd
noncomputable def c3057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3057t⟩
theorem c3057t_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057t.values = true := by
  decide +kernel
noncomputable def c3057 : VerifiedNonhalting4 := ⟨c3057M,
  GhostNGram.check_neverHalts c3057M c3057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3057t_closed)⟩
noncomputable def c3058M : Machine 4 := unpackMachine4 20485271497
noncomputable def c3058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0fc83ce03c403003f0cfd
noncomputable def c3058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3058t⟩
theorem c3058t_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058t.values = true := by
  decide +kernel
noncomputable def c3058 : VerifiedNonhalting4 := ⟨c3058M,
  GhostNGram.check_neverHalts c3058M c3058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3058t_closed)⟩
noncomputable def c3059M : Machine 4 := unpackMachine4 21765271497
noncomputable def c3059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3f20f380fd00c00fc03c4cfd
noncomputable def c3059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3059t⟩
theorem c3059t_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059t.values = true := by
  decide +kernel
noncomputable def c3059 : VerifiedNonhalting4 := ⟨c3059M,
  GhostNGram.check_neverHalts c3059M c3059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3059t_closed)⟩
noncomputable def c3060M : Machine 4 := unpackMachine4 1294871277
noncomputable def c3060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c3f203383ce03c4cfd00c000c30c4032
noncomputable def c3060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3060t⟩
theorem c3060t_closed : every (GhostNGram.checkLocal c3060M c3060S 1) c3060t.values = true := by
  decide +kernel
noncomputable def c3060 : VerifiedNonhalting4 := ⟨c3060M,
  GhostNGram.check_neverHalts c3060M c3060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3060t_closed)⟩
noncomputable def c3061M : Machine 4 := unpackMachine4 1294871477
noncomputable def c3061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f233f7cfd30c80f100c003cf0c70f1
noncomputable def c3061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f00f033f3ce3fc8cce0f38fce
noncomputable def c3061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3061tl c3061tr
noncomputable def c3061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3061t⟩
theorem c3061tl_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061tl.values = true := by
  decide +kernel
theorem c3061tr_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061tr.values = true := by
  decide +kernel
theorem c3061t_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3061tl c3061tr (by decide +kernel) c3061tl_closed c3061tr_closed
noncomputable def c3061 : VerifiedNonhalting4 := ⟨c3061M,
  GhostNGram.check_neverHalts c3061M c3061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3061t_closed)⟩
noncomputable def c3062M : Machine 4 := unpackMachine4 3918871217
noncomputable def c3062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3ce000c3f200c00f133f400e
noncomputable def c3062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3062t⟩
theorem c3062t_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062t.values = true := by
  decide +kernel
noncomputable def c3062 : VerifiedNonhalting4 := ⟨c3062M,
  GhostNGram.check_neverHalts c3062M c3062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3062t_closed)⟩
noncomputable def c3063M : Machine 4 := unpackMachine4 4558871217
noncomputable def c3063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e0f3803303f4cfd00c0c3003c43f2
noncomputable def c3063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3063t⟩
theorem c3063t_closed : every (GhostNGram.checkLocal c3063M c3063S 1) c3063t.values = true := by
  decide +kernel
noncomputable def c3063 : VerifiedNonhalting4 := ⟨c3063M,
  GhostNGram.check_neverHalts c3063M c3063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3063t_closed)⟩
noncomputable def c3064M : Machine 4 := unpackMachine4 5198871217
noncomputable def c3064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003003c3f200c00f133f43ce
noncomputable def c3064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3064t⟩
theorem c3064t_closed : every (GhostNGram.checkLocal c3064M c3064S 1) c3064t.values = true := by
  decide +kernel
noncomputable def c3064 : VerifiedNonhalting4 := ⟨c3064M,
  GhostNGram.check_neverHalts c3064M c3064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3064t_closed)⟩
noncomputable def c3065M : Machine 4 := unpackMachine4 5838871217
noncomputable def c3065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3ce00cc00f03f4cfd00c0c3003c43f2
noncomputable def c3065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3065t⟩
theorem c3065t_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065t.values = true := by
  decide +kernel
noncomputable def c3065 : VerifiedNonhalting4 := ⟨c3065M,
  GhostNGram.check_neverHalts c3065M c3065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3065t_closed)⟩
noncomputable def c3066M : Machine 4 := unpackMachine4 14094871277
noncomputable def c3066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdc0c80fdc3f4cfd30c40f100c0c3030330f1
noncomputable def c3066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcfce00fc0ffc3383cecfc8ff2033b3ce
noncomputable def c3066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3066tl c3066tr
noncomputable def c3066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3066t⟩
theorem c3066tl_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tl.values = true := by
  decide +kernel
theorem c3066tr_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tr.values = true := by
  decide +kernel
theorem c3066t_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3066tl c3066tr (by decide +kernel) c3066tl_closed c3066tr_closed
noncomputable def c3066 : VerifiedNonhalting4 := ⟨c3066M,
  GhostNGram.check_neverHalts c3066M c3066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3066t_closed)⟩
noncomputable def c3067M : Machine 4 := unpackMachine4 14094871477
noncomputable def c3067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c83f2c3f4cfdf3f40f1c3c4c3c00c0c30f0c40fd
noncomputable def c3067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcfceff3b03ff3383ce3fcbff2333b3ce
noncomputable def c3067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3067tl c3067tr
noncomputable def c3067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3067t⟩
theorem c3067tl_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067tl.values = true := by
  decide +kernel
theorem c3067tr_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067tr.values = true := by
  decide +kernel
theorem c3067t_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3067tl c3067tr (by decide +kernel) c3067tl_closed c3067tr_closed
noncomputable def c3067 : VerifiedNonhalting4 := ⟨c3067M,
  GhostNGram.check_neverHalts c3067M c3067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3067t_closed)⟩
noncomputable def c3068M : Machine 4 := unpackMachine4 16718871217
noncomputable def c3068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc00c0ffcf38c0e0f38fcecfcbcfd0fcb0f100c00f133f4ff2
noncomputable def c3068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3068t⟩
theorem c3068t_closed : every (GhostNGram.checkLocal c3068M c3068S 1) c3068t.values = true := by
  decide +kernel
noncomputable def c3068 : VerifiedNonhalting4 := ⟨c3068M,
  GhostNGram.check_neverHalts c3068M c3068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3068t_closed)⟩
noncomputable def c3069M : Machine 4 := unpackMachine4 17358871217
noncomputable def c3069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3f4cfdf3f70f100c0c3003c40fd
noncomputable def c3069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03303ff3ce3fc8c0e0f38fce
noncomputable def c3069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3069tl c3069tr
noncomputable def c3069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3069t⟩
theorem c3069tl_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069tl.values = true := by
  decide +kernel
theorem c3069tr_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069tr.values = true := by
  decide +kernel
theorem c3069t_closed : every (GhostNGram.checkLocal c3069M c3069S 1) c3069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3069tl c3069tr (by decide +kernel) c3069tl_closed c3069tr_closed
noncomputable def c3069 : VerifiedNonhalting4 := ⟨c3069M,
  GhostNGram.check_neverHalts c3069M c3069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3069t_closed)⟩
noncomputable def c3070M : Machine 4 := unpackMachine4 17998871217
noncomputable def c3070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cfdf3f43f2c3c4cf100c303003c7cf1
noncomputable def c3070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff00cc3f03fcfceffc83cecf3bfce
noncomputable def c3070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3070tl c3070tr
noncomputable def c3070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3070t⟩
theorem c3070tl_closed : every (GhostNGram.checkLocal c3070M c3070S 1) c3070tl.values = true := by
  decide +kernel
theorem c3070tr_closed : every (GhostNGram.checkLocal c3070M c3070S 1) c3070tr.values = true := by
  decide +kernel
theorem c3070t_closed : every (GhostNGram.checkLocal c3070M c3070S 1) c3070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3070tl c3070tr (by decide +kernel) c3070tl_closed c3070tr_closed
noncomputable def c3070 : VerifiedNonhalting4 := ⟨c3070M,
  GhostNGram.check_neverHalts c3070M c3070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3070t_closed)⟩
noncomputable def c3071M : Machine 4 := unpackMachine4 18638871217
noncomputable def c3071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f3f43f2cfcb0f100c3c3003c4cfd
noncomputable def c3071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fffce0f3b3ce3f3bc33
noncomputable def c3071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3071tl c3071tr
noncomputable def c3071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3071t⟩
theorem c3071tl_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071tl.values = true := by
  decide +kernel
theorem c3071tr_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071tr.values = true := by
  decide +kernel
theorem c3071t_closed : every (GhostNGram.checkLocal c3071M c3071S 1) c3071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3071tl c3071tr (by decide +kernel) c3071tl_closed c3071tr_closed
noncomputable def c3071 : VerifiedNonhalting4 := ⟨c3071M,
  GhostNGram.check_neverHalts c3071M c3071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3071t_closed)⟩
noncomputable def c3072M : Machine 4 := unpackMachine4 8542871217
noncomputable def c3072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cfce0ccccce0fc8ff20f3bffdf3f4ffdfcf403003c7c3d33f4cf2
noncomputable def c3072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3072t⟩
theorem c3072t_closed : every (GhostNGram.checkLocal c3072M c3072S 1) c3072t.values = true := by
  decide +kernel
noncomputable def c3072 : VerifiedNonhalting4 := ⟨c3072M,
  GhostNGram.check_neverHalts c3072M c3072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3072t_closed)⟩
noncomputable def c3073M : Machine 4 := unpackMachine4 21342871217
noncomputable def c3073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdfcf4cfdf3f43f100c00f003c7c3d
noncomputable def c3073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfce0ccccce33c83f23fc83ce
noncomputable def c3073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c3073tl c3073tr
noncomputable def c3073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3073t⟩
theorem c3073tl_closed : every (GhostNGram.checkLocal c3073M c3073S 1) c3073tl.values = true := by
  decide +kernel
theorem c3073tr_closed : every (GhostNGram.checkLocal c3073M c3073S 1) c3073tr.values = true := by
  decide +kernel
theorem c3073t_closed : every (GhostNGram.checkLocal c3073M c3073S 1) c3073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c3073tl c3073tr (by decide +kernel) c3073tl_closed c3073tr_closed
noncomputable def c3073 : VerifiedNonhalting4 := ⟨c3073M,
  GhostNGram.check_neverHalts c3073M c3073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3073t_closed)⟩
noncomputable def c3074M : Machine 4 := unpackMachine4 1317271297
noncomputable def c3074t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cffefff83fe3fcbff2cff83f233f7cfd03c40303333cccc3c73f2
noncomputable def c3074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3074t⟩
theorem c3074t_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074t.values = true := by
  decide +kernel
noncomputable def c3074 : VerifiedNonhalting4 := ⟨c3074M,
  GhostNGram.check_neverHalts c3074M c3074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3074t_closed)⟩
noncomputable def c3075M : Machine 4 := unpackMachine4 7717271297
noncomputable def c3075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f33f43f20ff80f100c0c3033300fd
noncomputable def c3075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3075t⟩
theorem c3075t_closed : every (GhostNGram.checkLocal c3075M c3075S 1) c3075t.values = true := by
  decide +kernel
noncomputable def c3075 : VerifiedNonhalting4 := ⟨c3075M,
  GhostNGram.check_neverHalts c3075M c3075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3075t_closed)⟩
noncomputable def c3076M : Machine 4 := unpackMachine4 14117271297
noncomputable def c3076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c40fdc3f7ccc00c0c3033300f1
noncomputable def c3076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fcff8ffefffbff20fcb3f23fc83fe
noncomputable def c3076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3076tl c3076tr
noncomputable def c3076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3076t⟩
theorem c3076tl_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076tl.values = true := by
  decide +kernel
theorem c3076tr_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076tr.values = true := by
  decide +kernel
theorem c3076t_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3076tl c3076tr (by decide +kernel) c3076tl_closed c3076tr_closed
noncomputable def c3076 : VerifiedNonhalting4 := ⟨c3076M,
  GhostNGram.check_neverHalts c3076M c3076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3076t_closed)⟩
noncomputable def c3077M : Machine 4 := unpackMachine4 20517271297
noncomputable def c3077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff0ff8ffd0fcb03f33f4fcc03c4ff000c0cf033303fd
noncomputable def c3077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3077t⟩
theorem c3077t_closed : every (GhostNGram.checkLocal c3077M c3077S 1) c3077t.values = true := by
  decide +kernel
noncomputable def c3077 : VerifiedNonhalting4 := ⟨c3077M,
  GhostNGram.check_neverHalts c3077M c3077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3077t_closed)⟩
noncomputable def c3078M : Machine 4 := unpackMachine4 21797271297
noncomputable def c3078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc3f20ff8cf100c0ccc03c4cfd
noncomputable def c3078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3078t⟩
theorem c3078t_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078t.values = true := by
  decide +kernel
noncomputable def c3078 : VerifiedNonhalting4 := ⟨c3078M,
  GhostNGram.check_neverHalts c3078M c3078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3078t_closed)⟩
noncomputable def c3079M : Machine 4 := unpackMachine4 1317271497
noncomputable def c3079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef03c3fe33f43f23ff80f133c4cfc00c3030f3f3cf1
noncomputable def c3079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3079t⟩
theorem c3079t_closed : every (GhostNGram.checkLocal c3079M c3079S 1) c3079t.values = true := by
  decide +kernel
noncomputable def c3079 : VerifiedNonhalting4 := ⟨c3079M,
  GhostNGram.check_neverHalts c3079M c3079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3079t_closed)⟩
noncomputable def c3080M : Machine 4 := unpackMachine4 10277271497
noncomputable def c3080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0fc8c3e0ff80f100c3c3033f0cfd
noncomputable def c3080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3080t⟩
theorem c3080t_closed : every (GhostNGram.checkLocal c3080M c3080S 1) c3080t.values = true := by
  decide +kernel
noncomputable def c3080 : VerifiedNonhalting4 := ⟨c3080M,
  GhostNGram.check_neverHalts c3080M c3080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3080t_closed)⟩
noncomputable def c3081M : Machine 4 := unpackMachine4 14117271497
noncomputable def c3081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc3f0fc83fe3ff80f133f4cfc00c3c30f3f3cfd
noncomputable def c3081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3081t⟩
theorem c3081t_closed : every (GhostNGram.checkLocal c3081M c3081S 1) c3081t.values = true := by
  decide +kernel
noncomputable def c3081 : VerifiedNonhalting4 := ⟨c3081M,
  GhostNGram.check_neverHalts c3081M c3081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3081t_closed)⟩
noncomputable def c3082M : Machine 4 := unpackMachine4 20517271497
noncomputable def c3082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fc83fe03c403033f0cfd
noncomputable def c3082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3082t⟩
theorem c3082t_closed : every (GhostNGram.checkLocal c3082M c3082S 1) c3082t.values = true := by
  decide +kernel
noncomputable def c3082 : VerifiedNonhalting4 := ⟨c3082M,
  GhostNGram.check_neverHalts c3082M c3082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3082t_closed)⟩
noncomputable def c3083M : Machine 4 := unpackMachine4 21797271497
noncomputable def c3083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fc83fe03c403033f0cfd
noncomputable def c3083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3083t⟩
theorem c3083t_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083t.values = true := by
  decide +kernel
noncomputable def c3083 : VerifiedNonhalting4 := ⟨c3083M,
  GhostNGram.check_neverHalts c3083M c3083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3083t_closed)⟩
noncomputable def c3084M : Machine 4 := unpackMachine4 1326871277
noncomputable def c3084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc83f2f3c4cfdf3f40f1c3c700c00c303030c4cf1
noncomputable def c3084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cffefff8c0fc3f83fe3fcbff203fb3fe
noncomputable def c3084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3084tl c3084tr
noncomputable def c3084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3084t⟩
theorem c3084tl_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tl.values = true := by
  decide +kernel
theorem c3084tr_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tr.values = true := by
  decide +kernel
theorem c3084t_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3084tl c3084tr (by decide +kernel) c3084tl_closed c3084tr_closed
noncomputable def c3084 : VerifiedNonhalting4 := ⟨c3084M,
  GhostNGram.check_neverHalts c3084M c3084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3084t_closed)⟩
noncomputable def c3085M : Machine 4 := unpackMachine4 1326871477
noncomputable def c3085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c83f2f3c4cfdf3f40f1c3c703c00c3030f0c4cf1
noncomputable def c3085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cffefffbc0ff3f83fe3fcbff233fb3fe
noncomputable def c3085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3085tl c3085tr
noncomputable def c3085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3085t⟩
theorem c3085tl_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085tl.values = true := by
  decide +kernel
theorem c3085tr_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085tr.values = true := by
  decide +kernel
theorem c3085t_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3085tl c3085tr (by decide +kernel) c3085tl_closed c3085tr_closed
noncomputable def c3085 : VerifiedNonhalting4 := ⟨c3085M,
  GhostNGram.check_neverHalts c3085M c3085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3085t_closed)⟩
noncomputable def c3086M : Machine 4 := unpackMachine4 3950871217
noncomputable def c3086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cfdf3f43f2c3c4cf100c303003c7cf1
noncomputable def c3086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffff8c03333f3feffcb03e0ff8ffe
noncomputable def c3086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3086tl c3086tr
noncomputable def c3086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3086t⟩
theorem c3086tl_closed : every (GhostNGram.checkLocal c3086M c3086S 1) c3086tl.values = true := by
  decide +kernel
theorem c3086tr_closed : every (GhostNGram.checkLocal c3086M c3086S 1) c3086tr.values = true := by
  decide +kernel
theorem c3086t_closed : every (GhostNGram.checkLocal c3086M c3086S 1) c3086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3086tl c3086tr (by decide +kernel) c3086tl_closed c3086tr_closed
noncomputable def c3086 : VerifiedNonhalting4 := ⟨c3086M,
  GhostNGram.check_neverHalts c3086M c3086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3086t_closed)⟩
noncomputable def c3087M : Machine 4 := unpackMachine4 4590871217
noncomputable def c3087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f3f43f2cfcb0f100c3c3003c4cfd
noncomputable def c3087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc33333cffec0f83fecffbffe
noncomputable def c3087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3087tl c3087tr
noncomputable def c3087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3087t⟩
theorem c3087tl_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087tl.values = true := by
  decide +kernel
theorem c3087tr_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087tr.values = true := by
  decide +kernel
theorem c3087t_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3087tl c3087tr (by decide +kernel) c3087tl_closed c3087tr_closed
noncomputable def c3087 : VerifiedNonhalting4 := ⟨c3087M,
  GhostNGram.check_neverHalts c3087M c3087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3087t_closed)⟩
noncomputable def c3088M : Machine 4 := unpackMachine4 5230871217
noncomputable def c3088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8cfd00c00f1c3c7cfd
noncomputable def c3088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fffe0ffb3fe3ff8003
noncomputable def c3088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c3088tl c3088tr
noncomputable def c3088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3088t⟩
theorem c3088tl_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088tl.values = true := by
  decide +kernel
theorem c3088tr_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088tr.values = true := by
  decide +kernel
theorem c3088t_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c3088tl c3088tr (by decide +kernel) c3088tl_closed c3088tr_closed
noncomputable def c3088 : VerifiedNonhalting4 := ⟨c3088M,
  GhostNGram.check_neverHalts c3088M c3088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3088t_closed)⟩
noncomputable def c3089M : Machine 4 := unpackMachine4 5870871217
noncomputable def c3089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cfdf3f43f2c3c40fd00c0c3003c70fd
noncomputable def c3089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf00cf00f333cffeffc83fecffbffe
noncomputable def c3089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3089tl c3089tr
noncomputable def c3089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3089t⟩
theorem c3089tl_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089tl.values = true := by
  decide +kernel
theorem c3089tr_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089tr.values = true := by
  decide +kernel
theorem c3089t_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3089tl c3089tr (by decide +kernel) c3089tl_closed c3089tr_closed
noncomputable def c3089 : VerifiedNonhalting4 := ⟨c3089M,
  GhostNGram.check_neverHalts c3089M c3089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3089t_closed)⟩
noncomputable def c3090M : Machine 4 := unpackMachine4 14126871277
noncomputable def c3090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc8cfdf3f703230c40f100c3c30f0330f1
noncomputable def c3090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffffe30fccff0ffb3feffc80fec3f8ffe
noncomputable def c3090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3090tl c3090tr
noncomputable def c3090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3090t⟩
theorem c3090tl_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090tl.values = true := by
  decide +kernel
theorem c3090tr_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090tr.values = true := by
  decide +kernel
theorem c3090t_closed : every (GhostNGram.checkLocal c3090M c3090S 1) c3090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3090tl c3090tr (by decide +kernel) c3090tl_closed c3090tr_closed
noncomputable def c3090 : VerifiedNonhalting4 := ⟨c3090M,
  GhostNGram.check_neverHalts c3090M c3090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3090t_closed)⟩
noncomputable def c3091M : Machine 4 := unpackMachine4 14126871477
noncomputable def c3091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cfdf3f7c3100c3c30f0f00f1
noncomputable def c3091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcffe33fbcfe0ffbffe
noncomputable def c3091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3091tl c3091tr
noncomputable def c3091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3091t⟩
theorem c3091tl_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091tl.values = true := by
  decide +kernel
theorem c3091tr_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091tr.values = true := by
  decide +kernel
theorem c3091t_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3091tl c3091tr (by decide +kernel) c3091tl_closed c3091tr_closed
noncomputable def c3091 : VerifiedNonhalting4 := ⟨c3091M,
  GhostNGram.check_neverHalts c3091M c3091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3091t_closed)⟩
noncomputable def c3092M : Machine 4 := unpackMachine4 16750871217
noncomputable def c3092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ffbc030fcbcf133f40f100c303033c7c3e
noncomputable def c3092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3092t⟩
theorem c3092t_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092t.values = true := by
  decide +kernel
noncomputable def c3092 : VerifiedNonhalting4 := ⟨c3092M,
  GhostNGram.check_neverHalts c3092M c3092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3092t_closed)⟩
noncomputable def c3093M : Machine 4 := unpackMachine4 17390871217
noncomputable def c3093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffef0cfcfd0fc80f100c3c3033f7c3e
noncomputable def c3093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3093t⟩
theorem c3093t_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093t.values = true := by
  decide +kernel
noncomputable def c3093 : VerifiedNonhalting4 := ⟨c3093M,
  GhostNGram.check_neverHalts c3093M c3093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3093t_closed)⟩
noncomputable def c3094M : Machine 4 := unpackMachine4 18030871217
noncomputable def c3094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff00cffefffbc3f0fcbcf133f40f100c303033c43fe
noncomputable def c3094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3094t⟩
theorem c3094t_closed : every (GhostNGram.checkLocal c3094M c3094S 1) c3094t.values = true := by
  decide +kernel
noncomputable def c3094 : VerifiedNonhalting4 := ⟨c3094M,
  GhostNGram.check_neverHalts c3094M c3094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3094t_closed)⟩
noncomputable def c3095M : Machine 4 := unpackMachine4 18670871217
noncomputable def c3095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc333ffbffef0ffcfd0fc80f100c3c3033f43fe
noncomputable def c3095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3095t⟩
theorem c3095t_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095t.values = true := by
  decide +kernel
noncomputable def c3095 : VerifiedNonhalting4 := ⟨c3095M,
  GhostNGram.check_neverHalts c3095M c3095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3095t_closed)⟩
noncomputable def c3096M : Machine 4 := unpackMachine4 766871237
noncomputable def c3096tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcb03f20c3f400f1c03c730fd3cf3033ccccf30c0cc000c3000cf0333f3cc
noncomputable def c3096tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcc3ff333fcfcff3cffcfc3fe03fcf03fef0fc803fe30ffb0ff3
noncomputable def c3096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c3096tl c3096tr
noncomputable def c3096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3096t⟩
theorem c3096tl_closed : every (GhostNGram.checkLocal c3096M c3096S 2) c3096tl.values = true := by
  decide +kernel
theorem c3096tr_closed : every (GhostNGram.checkLocal c3096M c3096S 2) c3096tr.values = true := by
  decide +kernel
theorem c3096t_closed : every (GhostNGram.checkLocal c3096M c3096S 2) c3096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c3096tl c3096tr (by decide +kernel) c3096tl_closed c3096tr_closed
noncomputable def c3096 : VerifiedNonhalting4 := ⟨c3096M,
  GhostNGram.check_neverHalts c3096M c3096S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3096t_closed)⟩
noncomputable def c3097M : Machine 4 := unpackMachine4 766871277
noncomputable def c3097tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc800f10c3f7c032fc33033cc000c3f00c3c3333031
noncomputable def c3097tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff30cfccf3f3fcfccf0f3303fbc0fe00ffbf0f3
noncomputable def c3097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c3097tl c3097tr
noncomputable def c3097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3097t⟩
theorem c3097tl_closed : every (GhostNGram.checkLocal c3097M c3097S 2) c3097tl.values = true := by
  decide +kernel
theorem c3097tr_closed : every (GhostNGram.checkLocal c3097M c3097S 2) c3097tr.values = true := by
  decide +kernel
theorem c3097t_closed : every (GhostNGram.checkLocal c3097M c3097S 2) c3097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c3097tl c3097tr (by decide +kernel) c3097tl_closed c3097tr_closed
noncomputable def c3097 : VerifiedNonhalting4 := ⟨c3097M,
  GhostNGram.check_neverHalts c3097M c3097S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3097t_closed)⟩
noncomputable def c3098M : Machine 4 := unpackMachine4 1282079297
noncomputable def c3098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cf0fc800f03c40300330cfd
noncomputable def c3098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3098t⟩
theorem c3098t_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098t.values = true := by
  decide +kernel
noncomputable def c3098 : VerifiedNonhalting4 := ⟨c3098M,
  GhostNGram.check_neverHalts c3098M c3098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3098t_closed)⟩
noncomputable def c3099M : Machine 4 := unpackMachine4 1282079437
noncomputable def c3099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccfd0fc80fc00c3c3030f00f1
noncomputable def c3099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3099t⟩
theorem c3099t_closed : every (GhostNGram.checkLocal c3099M c3099S 1) c3099t.values = true := by
  decide +kernel
noncomputable def c3099 : VerifiedNonhalting4 := ⟨c3099M,
  GhostNGram.check_neverHalts c3099M c3099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3099t_closed)⟩
noncomputable def c3100M : Machine 4 := unpackMachine4 1301279477
noncomputable def c3100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfdf0c40f1c3c733c03f303c00c003c0cf30fc
noncomputable def c3100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3ccce333c3cfcfc8ff230c8cf20fc8c0e
noncomputable def c3100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3100tl c3100tr
noncomputable def c3100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3100t⟩
theorem c3100tl_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100tl.values = true := by
  decide +kernel
theorem c3100tr_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100tr.values = true := by
  decide +kernel
theorem c3100t_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3100tl c3100tr (by decide +kernel) c3100tl_closed c3100tr_closed
noncomputable def c3100 : VerifiedNonhalting4 := ⟨c3100M,
  GhostNGram.check_neverHalts c3100M c3100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3100t_closed)⟩
noncomputable def c3101M : Machine 4 := unpackMachine4 1310879477
noncomputable def c3101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc0e003ccfd00c00fc03c43f2
noncomputable def c3101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3101t⟩
theorem c3101t_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101t.values = true := by
  decide +kernel
noncomputable def c3101 : VerifiedNonhalting4 := ⟨c3101M,
  GhostNGram.check_neverHalts c3101M c3101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3101t_closed)⟩
noncomputable def c3102M : Machine 4 := unpackMachine4 1317279477
noncomputable def c3102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f230f80f100c3c3003f0cfd
noncomputable def c3102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3102t⟩
theorem c3102t_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102t.values = true := by
  decide +kernel
noncomputable def c3102 : VerifiedNonhalting4 := ⟨c3102M,
  GhostNGram.check_neverHalts c3102M c3102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3102t_closed)⟩
noncomputable def c3103M : Machine 4 := unpackMachine4 1333279477
noncomputable def c3103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cf0fc8c3e03c403003f0cfd
noncomputable def c3103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3103t⟩
theorem c3103t_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103t.values = true := by
  decide +kernel
noncomputable def c3103 : VerifiedNonhalting4 := ⟨c3103M,
  GhostNGram.check_neverHalts c3103M c3103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3103t_closed)⟩
noncomputable def c3104M : Machine 4 := unpackMachine4 1342879477
noncomputable def c3104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0fc8c3e33f80f133f40fc00c003cf0c4c32
noncomputable def c3104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3104t⟩
theorem c3104t_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104t.values = true := by
  decide +kernel
noncomputable def c3104 : VerifiedNonhalting4 := ⟨c3104M,
  GhostNGram.check_neverHalts c3104M c3104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3104t_closed)⟩
noncomputable def c3105M : Machine 4 := unpackMachine4 1285279497
noncomputable def c3105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f20f38c0f03c4cf100c303003f0cfd
noncomputable def c3105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3105t⟩
theorem c3105t_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105t.values = true := by
  decide +kernel
noncomputable def c3105 : VerifiedNonhalting4 := ⟨c3105M,
  GhostNGram.check_neverHalts c3105M c3105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3105t_closed)⟩
noncomputable def c3106M : Machine 4 := unpackMachine4 1291679497
noncomputable def c3106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303c3cf03383f200383ce33f40f133c40fc00c303030c4032
noncomputable def c3106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3106t⟩
theorem c3106t_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106t.values = true := by
  decide +kernel
noncomputable def c3106 : VerifiedNonhalting4 := ⟨c3106M,
  GhostNGram.check_neverHalts c3106M c3106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3106t_closed)⟩
noncomputable def c3107M : Machine 4 := unpackMachine4 1301279497
noncomputable def c3107tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f1003f00cfc003c4c3f0000c0c03003cc0cff0
noncomputable def c3107tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf03f38300f0fc3c03f20ffc430fd0f3f403ce
noncomputable def c3107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c3107tl c3107tr
noncomputable def c3107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c3107t⟩
theorem c3107tl_closed : every (GhostNGram.checkLocal c3107M c3107S 2) c3107tl.values = true := by
  decide +kernel
theorem c3107tr_closed : every (GhostNGram.checkLocal c3107M c3107S 2) c3107tr.values = true := by
  decide +kernel
theorem c3107t_closed : every (GhostNGram.checkLocal c3107M c3107S 2) c3107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c3107tl c3107tr (by decide +kernel) c3107tl_closed c3107tr_closed
noncomputable def c3107 : VerifiedNonhalting4 := ⟨c3107M,
  GhostNGram.check_neverHalts c3107M c3107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3107t_closed)⟩
noncomputable def c3108M : Machine 4 := unpackMachine4 1307679497
noncomputable def c3108t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c03cf00f380f3200fc80fce0ffc430f10cfc400fc000c0c030003c430fd
noncomputable def c3108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c3108t⟩
theorem c3108t_closed : every (GhostNGram.checkLocal c3108M c3108S 2) c3108t.values = true := by
  decide +kernel
noncomputable def c3108 : VerifiedNonhalting4 := ⟨c3108M,
  GhostNGram.check_neverHalts c3108M c3108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3108t_closed)⟩
noncomputable def c3109M : Machine 4 := unpackMachine4 1317279497
noncomputable def c3109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc0ff03cffe0fc83fefffbcf103c4cf133f0030c0c00fcf3f0cfd
noncomputable def c3109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3109t⟩
theorem c3109t_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109t.values = true := by
  decide +kernel
noncomputable def c3109 : VerifiedNonhalting4 := ⟨c3109M,
  GhostNGram.check_neverHalts c3109M c3109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3109t_closed)⟩
noncomputable def c3110M : Machine 4 := unpackMachine4 1320479497
noncomputable def c3110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f20ff8c0f03c4cf100c303003f0cfd
noncomputable def c3110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3110t⟩
theorem c3110t_closed : every (GhostNGram.checkLocal c3110M c3110S 1) c3110t.values = true := by
  decide +kernel
noncomputable def c3110 : VerifiedNonhalting4 := ⟨c3110M,
  GhostNGram.check_neverHalts c3110M c3110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3110t_closed)⟩
noncomputable def c3111M : Machine 4 := unpackMachine4 1323679497
noncomputable def c3111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3233c7cf133f7c3100c303003f00f1
noncomputable def c3111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fffe303c3fef0f8cfef3f8ffe
noncomputable def c3111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3111tl c3111tr
noncomputable def c3111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3111t⟩
theorem c3111tl_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111tl.values = true := by
  decide +kernel
theorem c3111tr_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111tr.values = true := by
  decide +kernel
theorem c3111t_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3111tl c3111tr (by decide +kernel) c3111tl_closed c3111tr_closed
noncomputable def c3111 : VerifiedNonhalting4 := ⟨c3111M,
  GhostNGram.check_neverHalts c3111M c3111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3111t_closed)⟩
noncomputable def c3112M : Machine 4 := unpackMachine4 1336479497
noncomputable def c3112tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x251a0eeb6dca368bbadb728da00036dc9468000db728da0eeb6dc0024000e2f00090eeb8bc000000006028d40000180945000006000092eeb8bc
noncomputable def c3112tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1288eebbd16d1abbaef440002eebbc96d1a3baef463468eebbd18d1a000ee841288003ba10000000ca0400380037956d1a000ee840000eebbc9
noncomputable def c3112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2549649159900) c3112tll c3112tlr
noncomputable def c3112trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x900775c6002575dd71a51a00775b6a36975dd6da51a5d775b600000194e080005d7738204a2bbaef440038eeb7dd000ebbadf768da00775b6
noncomputable def c3112trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4a375de8bc1288077a2f6d1b75de8be346dd77a2f000175be47db468077a2f8d1a000103c128800040f000001be47e3468077a2f
noncomputable def c3112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1874350572559) c3112trl c3112trr
noncomputable def c3112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2424155585489) c3112tl c3112tr
noncomputable def c3112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2ebb80775dd63bac0018000), (unpackWindows 7 3 5 0x128d28da001204a31a35b468000), c3112t⟩
theorem c3112tll_closed : every (GhostNGram.checkLocal c3112M c3112S 2) c3112tll.values = true := by
  decide +kernel
theorem c3112tlr_closed : every (GhostNGram.checkLocal c3112M c3112S 2) c3112tlr.values = true := by
  decide +kernel
theorem c3112tl_closed : every (GhostNGram.checkLocal c3112M c3112S 2) c3112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2549649159900) c3112tll c3112tlr (by decide +kernel) c3112tll_closed c3112tlr_closed
theorem c3112trl_closed : every (GhostNGram.checkLocal c3112M c3112S 2) c3112trl.values = true := by
  decide +kernel
theorem c3112trr_closed : every (GhostNGram.checkLocal c3112M c3112S 2) c3112trr.values = true := by
  decide +kernel
theorem c3112tr_closed : every (GhostNGram.checkLocal c3112M c3112S 2) c3112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1874350572559) c3112trl c3112trr (by decide +kernel) c3112trl_closed c3112trr_closed
theorem c3112t_closed : every (GhostNGram.checkLocal c3112M c3112S 2) c3112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2424155585489) c3112tl c3112tr (by decide +kernel) c3112tl_closed c3112tr_closed
noncomputable def c3112 : VerifiedNonhalting4 := ⟨c3112M,
  GhostNGram.check_neverHalts c3112M c3112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3112t_closed)⟩
noncomputable def c3113M : Machine 4 := unpackMachine4 3266079237
noncomputable def c3113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0fc80fdc3f4cfdf3300f100c300c33330f1
noncomputable def c3113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcfccff33fcbff20fcfff3
noncomputable def c3113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3113tl c3113tr
noncomputable def c3113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3113t⟩
theorem c3113tl_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113tl.values = true := by
  decide +kernel
theorem c3113tr_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113tr.values = true := by
  decide +kernel
theorem c3113t_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3113tl c3113tr (by decide +kernel) c3113tl_closed c3113tr_closed
noncomputable def c3113 : VerifiedNonhalting4 := ⟨c3113M,
  GhostNGram.check_neverHalts c3113M c3113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3113t_closed)⟩
noncomputable def c3114M : Machine 4 := unpackMachine4 3845279257
noncomputable def c3114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0fc800e0338c3d33f403100c000c03c40f2
noncomputable def c3114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3114t⟩
theorem c3114t_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114t.values = true := by
  decide +kernel
noncomputable def c3114 : VerifiedNonhalting4 := ⟨c3114M,
  GhostNGram.check_neverHalts c3114M c3114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3114t_closed)⟩
noncomputable def c3115M : Machine 4 := unpackMachine4 3854879217
noncomputable def c3115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fc80ce003ccfd00c0c3103c4032
noncomputable def c3115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3115t⟩
theorem c3115t_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115t.values = true := by
  decide +kernel
noncomputable def c3115 : VerifiedNonhalting4 := ⟨c3115M,
  GhostNGram.check_neverHalts c3115M c3115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3115t_closed)⟩
noncomputable def c3116M : Machine 4 := unpackMachine4 3877279237
noncomputable def c3116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f70f133c4cfd3030ccc00c3030c0300f1
noncomputable def c3116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfcff83cfcf3f0fecfc8ff203f83fe
noncomputable def c3116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3116tl c3116tr
noncomputable def c3116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3116t⟩
theorem c3116tl_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116tl.values = true := by
  decide +kernel
theorem c3116tr_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116tr.values = true := by
  decide +kernel
theorem c3116t_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3116tl c3116tr (by decide +kernel) c3116tl_closed c3116tr_closed
noncomputable def c3116 : VerifiedNonhalting4 := ⟨c3116M,
  GhostNGram.check_neverHalts c3116M c3116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3116t_closed)⟩
noncomputable def c3117M : Machine 4 := unpackMachine4 3877279277
noncomputable def c3117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3cfcf3c0fecfc8ff2c3fb03233f7cfd03c40303030c31c3c43f2
noncomputable def c3117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3117t⟩
theorem c3117t_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117t.values = true := by
  decide +kernel
noncomputable def c3117 : VerifiedNonhalting4 := ⟨c3117M,
  GhostNGram.check_neverHalts c3117M c3117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3117t_closed)⟩
noncomputable def c3118M : Machine 4 := unpackMachine4 3877279337
noncomputable def c3118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f203f80f100c000c3030cfd
noncomputable def c3118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3118t⟩
theorem c3118t_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118t.values = true := by
  decide +kernel
noncomputable def c3118 : VerifiedNonhalting4 := ⟨c3118M,
  GhostNGram.check_neverHalts c3118M c3118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3118t_closed)⟩
noncomputable def c3119M : Machine 4 := unpackMachine4 3877279397
noncomputable def c3119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f203f800f03c4cfd00c0c0c30c4032
noncomputable def c3119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3119t⟩
theorem c3119t_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119t.values = true := by
  decide +kernel
noncomputable def c3119 : VerifiedNonhalting4 := ⟨c3119M,
  GhostNGram.check_neverHalts c3119M c3119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3119t_closed)⟩
noncomputable def c3120M : Machine 4 := unpackMachine4 3877279437
noncomputable def c3120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f203f80f100c3c3030f0cfd
noncomputable def c3120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3120t⟩
theorem c3120t_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120t.values = true := by
  decide +kernel
noncomputable def c3120 : VerifiedNonhalting4 := ⟨c3120M,
  GhostNGram.check_neverHalts c3120M c3120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3120t_closed)⟩
noncomputable def c3121M : Machine 4 := unpackMachine4 3877279457
noncomputable def c3121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe0f3c3f203f8cfef0c40f100c0c3cf0f0cfd
noncomputable def c3121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3121t⟩
theorem c3121t_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121t.values = true := by
  decide +kernel
noncomputable def c3121 : VerifiedNonhalting4 := ⟨c3121M,
  GhostNGram.check_neverHalts c3121M c3121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3121t_closed)⟩
noncomputable def c3122M : Machine 4 := unpackMachine4 3877279477
noncomputable def c3122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f83cf0fc80fe33f80f133f7c3c00c0c3cf0c7c32
noncomputable def c3122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3122t⟩
theorem c3122t_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122t.values = true := by
  decide +kernel
noncomputable def c3122 : VerifiedNonhalting4 := ⟨c3122M,
  GhostNGram.check_neverHalts c3122M c3122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3122t_closed)⟩
noncomputable def c3123M : Machine 4 := unpackMachine4 3877279537
noncomputable def c3123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf03f83fe3ff43f133f43f23ff0cfc0ff0c3c00c03f003f00f1
noncomputable def c3123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3123t⟩
theorem c3123t_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123t.values = true := by
  decide +kernel
noncomputable def c3123 : VerifiedNonhalting4 := ⟨c3123M,
  GhostNGram.check_neverHalts c3123M c3123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3123t_closed)⟩
noncomputable def c3124M : Machine 4 := unpackMachine4 3877279577
noncomputable def c3124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3cf0fc80fe03c403030f0cfd
noncomputable def c3124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3124t⟩
theorem c3124t_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124t.values = true := by
  decide +kernel
noncomputable def c3124 : VerifiedNonhalting4 := ⟨c3124M,
  GhostNGram.check_neverHalts c3124M c3124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3124t_closed)⟩
noncomputable def c3125M : Machine 4 := unpackMachine4 3886879217
noncomputable def c3125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3cfcf3f0fe3fc80fe303c3f2f3f7032c3c403030c40f133f73f2
noncomputable def c3125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c3125t⟩
theorem c3125t_closed : every (GhostNGram.checkLocal c3125M c3125S 1) c3125t.values = true := by
  decide +kernel
noncomputable def c3125 : VerifiedNonhalting4 := ⟨c3125M,
  GhostNGram.check_neverHalts c3125M c3125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3125t_closed)⟩
noncomputable def c3126M : Machine 4 := unpackMachine4 5186079217
noncomputable def c3126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3f200c00f133f4003
noncomputable def c3126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c3126t⟩
theorem c3126t_closed : every (GhostNGram.checkLocal c3126M c3126S 1) c3126t.values = true := by
  decide +kernel
noncomputable def c3126 : VerifiedNonhalting4 := ⟨c3126M,
  GhostNGram.check_neverHalts c3126M c3126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3126t_closed)⟩
noncomputable def c3127M : Machine 4 := unpackMachine4 5826079237
noncomputable def c3127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc8cfd03f70fdf3f7ccc03c700c00c0c3033330f1
noncomputable def c3127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3cff3ffcc3f3ffc8033cfcc00f
noncomputable def c3127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3127tl c3127tr
noncomputable def c3127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3127t⟩
theorem c3127tl_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127tl.values = true := by
  decide +kernel
theorem c3127tr_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127tr.values = true := by
  decide +kernel
theorem c3127t_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3127tl c3127tr (by decide +kernel) c3127tl_closed c3127tr_closed
noncomputable def c3127 : VerifiedNonhalting4 := ⟨c3127M,
  GhostNGram.check_neverHalts c3127M c3127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3127t_closed)⟩
noncomputable def c3128M : Machine 4 := unpackMachine4 5826079457
noncomputable def c3128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2cfc8ff2f3f70fd33f43f2f0f40f1c3c4cfc00c0c30f3f00fd
noncomputable def c3128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf033c00fc03cff30fcf3f3ffcf0cf
noncomputable def c3128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c3128tl c3128tr
noncomputable def c3128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3128t⟩
theorem c3128tl_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128tl.values = true := by
  decide +kernel
theorem c3128tr_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128tr.values = true := by
  decide +kernel
theorem c3128t_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c3128tl c3128tr (by decide +kernel) c3128tl_closed c3128tr_closed
noncomputable def c3128 : VerifiedNonhalting4 := ⟨c3128M,
  GhostNGram.check_neverHalts c3128M c3128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3128t_closed)⟩
noncomputable def c3129M : Machine 4 := unpackMachine4 10245279437
noncomputable def c3129tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f3cfcf0f00fcc3f03f0cfc00f000c3c30c3c0c3c
noncomputable def c3129tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc7cf10fc73f103c70f1cff0ffcfff0cf1
noncomputable def c3129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c3129tll c3129tlr
noncomputable def c3129trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcbf320fcb3f20ccb332f3f4ffdfff4f32
noncomputable def c3129trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ffce0f3f3cf0f3b3cecc38f0efc38fce
noncomputable def c3129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c3129trl c3129trr
noncomputable def c3129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3129tl c3129tr
noncomputable def c3129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3129t⟩
theorem c3129tll_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129tll.values = true := by
  decide +kernel
theorem c3129tlr_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129tlr.values = true := by
  decide +kernel
theorem c3129tl_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c3129tll c3129tlr (by decide +kernel) c3129tll_closed c3129tlr_closed
theorem c3129trl_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129trl.values = true := by
  decide +kernel
theorem c3129trr_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129trr.values = true := by
  decide +kernel
theorem c3129tr_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c3129trl c3129trr (by decide +kernel) c3129trl_closed c3129trr_closed
theorem c3129t_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3129tl c3129tr (by decide +kernel) c3129tl_closed c3129tr_closed
noncomputable def c3129 : VerifiedNonhalting4 := ⟨c3129M,
  GhostNGram.check_neverHalts c3129M c3129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3129t_closed)⟩
noncomputable def c3130M : Machine 4 := unpackMachine4 10245279497
noncomputable def c3130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4cf10fc4ff103f03fc00c00f00fc00f1
noncomputable def c3130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cccf0f3c30e0cc83f200383ce
noncomputable def c3130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3130tl c3130tr
noncomputable def c3130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3130t⟩
theorem c3130tl_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130tl.values = true := by
  decide +kernel
theorem c3130tr_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130tr.values = true := by
  decide +kernel
theorem c3130t_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3130tl c3130tr (by decide +kernel) c3130tl_closed c3130tr_closed
noncomputable def c3130 : VerifiedNonhalting4 := ⟨c3130M,
  GhostNGram.check_neverHalts c3130M c3130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3130t_closed)⟩
noncomputable def c3131M : Machine 4 := unpackMachine4 10277279237
noncomputable def c3131tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c4f3ccfcf3000f1f033033cc000c3000c3033333cc
noncomputable def c3131tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf3203ccb0f3233cc830fdccfc4f3f1fcfc730fd
noncomputable def c3131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c3131tll c3131tlr
noncomputable def c3131trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ffe30fcbc3f203ff803f2cfcc8ff32ffccb03f2
noncomputable def c3131trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cf00f3f03cf30f3cfffef3ff83ffecfffbfffe
noncomputable def c3131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c3131trl c3131trr
noncomputable def c3131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c3131tl c3131tr
noncomputable def c3131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3131t⟩
theorem c3131tll_closed : every (GhostNGram.checkLocal c3131M c3131S 2) c3131tll.values = true := by
  decide +kernel
theorem c3131tlr_closed : every (GhostNGram.checkLocal c3131M c3131S 2) c3131tlr.values = true := by
  decide +kernel
theorem c3131tl_closed : every (GhostNGram.checkLocal c3131M c3131S 2) c3131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c3131tll c3131tlr (by decide +kernel) c3131tll_closed c3131tlr_closed
theorem c3131trl_closed : every (GhostNGram.checkLocal c3131M c3131S 2) c3131trl.values = true := by
  decide +kernel
theorem c3131trr_closed : every (GhostNGram.checkLocal c3131M c3131S 2) c3131trr.values = true := by
  decide +kernel
theorem c3131tr_closed : every (GhostNGram.checkLocal c3131M c3131S 2) c3131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c3131trl c3131trr (by decide +kernel) c3131trl_closed c3131trr_closed
theorem c3131t_closed : every (GhostNGram.checkLocal c3131M c3131S 2) c3131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c3131tl c3131tr (by decide +kernel) c3131tl_closed c3131tr_closed
noncomputable def c3131 : VerifiedNonhalting4 := ⟨c3131M,
  GhostNGram.check_neverHalts c3131M c3131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3131t_closed)⟩
noncomputable def c3132M : Machine 4 := unpackMachine4 10277279277
noncomputable def c3132t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffe00f3c03f2300c80f32303f800f10cfc433cc000c3300ccc0c430fd
noncomputable def c3132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c3132t⟩
theorem c3132t_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132t.values = true := by
  decide +kernel
noncomputable def c3132 : VerifiedNonhalting4 := ⟨c3132M,
  GhostNGram.check_neverHalts c3132M c3132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3132t_closed)⟩
noncomputable def c3133M : Machine 4 := unpackMachine4 10277279437
noncomputable def c3133tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x2553400cb7ce095490000d52c45524000354b152550000090c0000000000c009549000003004552400000c0174550000090c
noncomputable def c3133tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x174400035531154d6df6df3801735b7db7ce005cd2df6df380173400cb7ce0954d2df6df3845534b7db7ce0954d6df6df38
noncomputable def c3133tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 304895436709688) c3133tlll c3133tllr
noncomputable def c3133tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1c00034c5400176df6d184000000003140400170034d18454955b7db25f174556df6c97c0005cb7db461152552df6c97c5495400cb25f174550032c97c45525f6df55b115490cb7d56c0174432df55b095497db7d56c01745f6df55b174552df6c97c
noncomputable def c3133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 164140978525548) c3133tll c3133tlr
noncomputable def c3133trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x5495432ce349800000d38571e00001f6e15c7800000d3607020001db7db85c400000031470200001f6dc1c0800070034e1615d155f6df6cd400177db7db350005c32df6cd574550000cb255495432df6cd574550cb7db3554955f6df6cd400072df6e171
noncomputable def c3133trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1b7db717c05d16df6ce5700000b7db717c95496df6ce5745524b7db395c05d12df6ce5745525b7db395c05d10032ce572552400cb395d15490032ce570005df6ce351952557db38d265d155f6ce349800170cb38d460000000d3607c95492df6ce57
noncomputable def c3133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 409383610846502) c3133trl c3133trr
noncomputable def c3133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 372000002460453) c3133tl c3133tr
noncomputable def c3133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x7db7c32df6df6cb7db0034c00cb0000c0000), (unpackWindows 7 3 6 0x175d1555255017451549255240000), c3133t⟩
theorem c3133tlll_closed : every (GhostNGram.checkLocal c3133M c3133S 2) c3133tlll.values = true := by
  decide +kernel
theorem c3133tllr_closed : every (GhostNGram.checkLocal c3133M c3133S 2) c3133tllr.values = true := by
  decide +kernel
theorem c3133tll_closed : every (GhostNGram.checkLocal c3133M c3133S 2) c3133tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 304895436709688) c3133tlll c3133tllr (by decide +kernel) c3133tlll_closed c3133tllr_closed
theorem c3133tlr_closed : every (GhostNGram.checkLocal c3133M c3133S 2) c3133tlr.values = true := by
  decide +kernel
theorem c3133tl_closed : every (GhostNGram.checkLocal c3133M c3133S 2) c3133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 164140978525548) c3133tll c3133tlr (by decide +kernel) c3133tll_closed c3133tlr_closed
theorem c3133trl_closed : every (GhostNGram.checkLocal c3133M c3133S 2) c3133trl.values = true := by
  decide +kernel
theorem c3133trr_closed : every (GhostNGram.checkLocal c3133M c3133S 2) c3133trr.values = true := by
  decide +kernel
theorem c3133tr_closed : every (GhostNGram.checkLocal c3133M c3133S 2) c3133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 409383610846502) c3133trl c3133trr (by decide +kernel) c3133trl_closed c3133trr_closed
theorem c3133t_closed : every (GhostNGram.checkLocal c3133M c3133S 2) c3133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 372000002460453) c3133tl c3133tr (by decide +kernel) c3133tl_closed c3133tr_closed
noncomputable def c3133 : VerifiedNonhalting4 := ⟨c3133M,
  GhostNGram.check_neverHalts c3133M c3133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3133t_closed)⟩
noncomputable def c3134M : Machine 4 := unpackMachine4 10277279477
noncomputable def c3134t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff803cf3c3f80f3200fcbf0fe0c3f400f10cfc433fc000c3f03cfc0c7f032
noncomputable def c3134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3134t⟩
theorem c3134t_closed : every (GhostNGram.checkLocal c3134M c3134S 2) c3134t.values = true := by
  decide +kernel
noncomputable def c3134 : VerifiedNonhalting4 := ⟨c3134M,
  GhostNGram.check_neverHalts c3134M c3134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3134t_closed)⟩
noncomputable def c3135M : Machine 4 := unpackMachine4 10277279497
noncomputable def c3135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f133c4ff1ffc0cfc00c3c30f3c0ffc
noncomputable def c3135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03fccf0f3cf3e0cc83f230f83fe
noncomputable def c3135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3135tl c3135tr
noncomputable def c3135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3135t⟩
theorem c3135tl_closed : every (GhostNGram.checkLocal c3135M c3135S 1) c3135tl.values = true := by
  decide +kernel
theorem c3135tr_closed : every (GhostNGram.checkLocal c3135M c3135S 1) c3135tr.values = true := by
  decide +kernel
theorem c3135t_closed : every (GhostNGram.checkLocal c3135M c3135S 1) c3135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3135tl c3135tr (by decide +kernel) c3135tl_closed c3135tr_closed
noncomputable def c3135 : VerifiedNonhalting4 := ⟨c3135M,
  GhostNGram.check_neverHalts c3135M c3135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3135t_closed)⟩
noncomputable def c3136M : Machine 4 := unpackMachine4 11714079217
noncomputable def c3136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f20c0c0cf33f4ffd00c00f130f40f2
noncomputable def c3136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3136t⟩
theorem c3136t_closed : every (GhostNGram.checkLocal c3136M c3136S 1) c3136t.values = true := by
  decide +kernel
noncomputable def c3136 : VerifiedNonhalting4 := ⟨c3136M,
  GhostNGram.check_neverHalts c3136M c3136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3136t_closed)⟩
noncomputable def c3137M : Machine 4 := unpackMachine4 12226079237
noncomputable def c3137tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3300c0c33ff00fc0ff00030cf0fcc00f00cc003030c3c303cc3cf0
noncomputable def c3137tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfdcfc70f10fc40fdff333cc3f33cccc330ccc0f300f1
noncomputable def c3137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c3137tll c3137tlr
noncomputable def c3137trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf33f0cf03330cc333ffcb3f23fcbffdcff4ffd0fc8033
noncomputable def c3137trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcffc3f30f3c3c3cff03f00f303fff3cfccff3003c30f
noncomputable def c3137tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c3137trl c3137trr
noncomputable def c3137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3137tl c3137tr
noncomputable def c3137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c3137t⟩
theorem c3137tll_closed : every (GhostNGram.checkLocal c3137M c3137S 1) c3137tll.values = true := by
  decide +kernel
theorem c3137tlr_closed : every (GhostNGram.checkLocal c3137M c3137S 1) c3137tlr.values = true := by
  decide +kernel
theorem c3137tl_closed : every (GhostNGram.checkLocal c3137M c3137S 1) c3137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c3137tll c3137tlr (by decide +kernel) c3137tll_closed c3137tlr_closed
theorem c3137trl_closed : every (GhostNGram.checkLocal c3137M c3137S 1) c3137trl.values = true := by
  decide +kernel
theorem c3137trr_closed : every (GhostNGram.checkLocal c3137M c3137S 1) c3137trr.values = true := by
  decide +kernel
theorem c3137tr_closed : every (GhostNGram.checkLocal c3137M c3137S 1) c3137tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c3137trl c3137trr (by decide +kernel) c3137trl_closed c3137trr_closed
theorem c3137t_closed : every (GhostNGram.checkLocal c3137M c3137S 1) c3137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3137tl c3137tr (by decide +kernel) c3137tl_closed c3137tr_closed
noncomputable def c3137 : VerifiedNonhalting4 := ⟨c3137M,
  GhostNGram.check_neverHalts c3137M c3137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3137t_closed)⟩
noncomputable def c3138M : Machine 4 := unpackMachine4 12226079457
noncomputable def c3138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f4cfd03c7c3dfcf4ff033f0f3000c0c3033c0ffc
noncomputable def c3138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3f30c3cccf0fc80330ff4ffdfff4333
noncomputable def c3138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3138tl c3138tr
noncomputable def c3138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3138t⟩
theorem c3138tl_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138tl.values = true := by
  decide +kernel
theorem c3138tr_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138tr.values = true := by
  decide +kernel
theorem c3138t_closed : every (GhostNGram.checkLocal c3138M c3138S 1) c3138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3138tl c3138tr (by decide +kernel) c3138tl_closed c3138tr_closed
noncomputable def c3138 : VerifiedNonhalting4 := ⟨c3138M,
  GhostNGram.check_neverHalts c3138M c3138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3138t_closed)⟩
noncomputable def c3139M : Machine 4 := unpackMachine4 14082079237
noncomputable def c3139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffff2cfc8ff20fffcfdc3c4cfdf330030c030ccc03c43f2
noncomputable def c3139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3139t⟩
theorem c3139t_closed : every (GhostNGram.checkLocal c3139M c3139S 1) c3139t.values = true := by
  decide +kernel
noncomputable def c3139 : VerifiedNonhalting4 := ⟨c3139M,
  GhostNGram.check_neverHalts c3139M c3139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3139t_closed)⟩
noncomputable def c3140M : Machine 4 := unpackMachine4 14466079257
noncomputable def c3140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f43f2330c0f100c030c333303d
noncomputable def c3140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3140t⟩
theorem c3140t_closed : every (GhostNGram.checkLocal c3140M c3140S 1) c3140t.values = true := by
  decide +kernel
noncomputable def c3140 : VerifiedNonhalting4 := ⟨c3140M,
  GhostNGram.check_neverHalts c3140M c3140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3140t_closed)⟩
noncomputable def c3141M : Machine 4 := unpackMachine4 14530079257
noncomputable def c3141tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313333cccc0c4f0c00c0c0cf033f0c
noncomputable def c3141tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf433dccf4c3d03c70f1c0f7c3d
noncomputable def c3141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c3141tll c3141tlr
noncomputable def c3141trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc83f23fc8cf233f7cfd03cbcf2
noncomputable def c3141trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff330fcc303ffcff
noncomputable def c3141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c3141trl c3141trr
noncomputable def c3141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3141tl c3141tr
noncomputable def c3141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3141t⟩
theorem c3141tll_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141tll.values = true := by
  decide +kernel
theorem c3141tlr_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141tlr.values = true := by
  decide +kernel
theorem c3141tl_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c3141tll c3141tlr (by decide +kernel) c3141tll_closed c3141tlr_closed
theorem c3141trl_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141trl.values = true := by
  decide +kernel
theorem c3141trr_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141trr.values = true := by
  decide +kernel
theorem c3141tr_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c3141trl c3141trr (by decide +kernel) c3141trl_closed c3141trr_closed
theorem c3141t_closed : every (GhostNGram.checkLocal c3141M c3141S 1) c3141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3141tl c3141tr (by decide +kernel) c3141tl_closed c3141tr_closed
noncomputable def c3141 : VerifiedNonhalting4 := ⟨c3141M,
  GhostNGram.check_neverHalts c3141M c3141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3141t_closed)⟩
noncomputable def c3142M : Machine 4 := unpackMachine4 15106079257
noncomputable def c3142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c43f1c0f43cc00c03f03330fcc
noncomputable def c3142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33cc3f33fccffd33f43fdcff43f2
noncomputable def c3142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3142tl c3142tr
noncomputable def c3142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3142t⟩
theorem c3142tl_closed : every (GhostNGram.checkLocal c3142M c3142S 1) c3142tl.values = true := by
  decide +kernel
theorem c3142tr_closed : every (GhostNGram.checkLocal c3142M c3142S 1) c3142tr.values = true := by
  decide +kernel
theorem c3142t_closed : every (GhostNGram.checkLocal c3142M c3142S 1) c3142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3142tl c3142tr (by decide +kernel) c3142tl_closed c3142tr_closed
noncomputable def c3142 : VerifiedNonhalting4 := ⟨c3142M,
  GhostNGram.check_neverHalts c3142M c3142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3142t_closed)⟩
noncomputable def c3143M : Machine 4 := unpackMachine4 15170079257
noncomputable def c3143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3f33fcc3f2cff4ffd33cccfdc0f70fd03c40303330fcc0fc43fd
noncomputable def c3143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3143t⟩
theorem c3143t_closed : every (GhostNGram.checkLocal c3143M c3143S 1) c3143t.values = true := by
  decide +kernel
noncomputable def c3143 : VerifiedNonhalting4 := ⟨c3143M,
  GhostNGram.check_neverHalts c3143M c3143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3143t_closed)⟩
noncomputable def c3144M : Machine 4 := unpackMachine4 14104479277
noncomputable def c3144tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0c43031cc0c733cc0f3333ccccff3030cc0fc333f0c0cc300030cc0333c0cccc3330cc
noncomputable def c3144tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3d0ccf7333dcc0f733f1cffc73c3dcc3c73f31003c7333100cc433310fcc73cf1
noncomputable def c3144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212017) c3144tll c3144tlr
noncomputable def c3144trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fc803f230fc80cf233cc8c0f2333c8cc32cfff4c032cf3f430fdcc3f43cfdccff4c332
noncomputable def c3144trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff00ffcc3ff033fccfce303fcccff33338c0ce03338cf0e33038c30e00338c3ce
noncomputable def c3144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c3144trl c3144trr
noncomputable def c3144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212797) c3144tl c3144tr
noncomputable def c3144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c3144t⟩
theorem c3144tll_closed : every (GhostNGram.checkLocal c3144M c3144S 2) c3144tll.values = true := by
  decide +kernel
theorem c3144tlr_closed : every (GhostNGram.checkLocal c3144M c3144S 2) c3144tlr.values = true := by
  decide +kernel
theorem c3144tl_closed : every (GhostNGram.checkLocal c3144M c3144S 2) c3144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212017) c3144tll c3144tlr (by decide +kernel) c3144tll_closed c3144tlr_closed
theorem c3144trl_closed : every (GhostNGram.checkLocal c3144M c3144S 2) c3144trl.values = true := by
  decide +kernel
theorem c3144trr_closed : every (GhostNGram.checkLocal c3144M c3144S 2) c3144trr.values = true := by
  decide +kernel
theorem c3144tr_closed : every (GhostNGram.checkLocal c3144M c3144S 2) c3144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c3144trl c3144trr (by decide +kernel) c3144trl_closed c3144trr_closed
theorem c3144t_closed : every (GhostNGram.checkLocal c3144M c3144S 2) c3144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212797) c3144tl c3144tr (by decide +kernel) c3144tl_closed c3144tr_closed
noncomputable def c3144 : VerifiedNonhalting4 := ⟨c3144M,
  GhostNGram.check_neverHalts c3144M c3144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3144t_closed)⟩
noncomputable def c3145M : Machine 4 := unpackMachine4 14136479277
noncomputable def c3145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0ffb3fec0f8ffd0fcb0fe3fc4cf10fc4fcc00c0ccc03c4cfd
noncomputable def c3145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3145t⟩
theorem c3145t_closed : every (GhostNGram.checkLocal c3145M c3145S 1) c3145t.values = true := by
  decide +kernel
noncomputable def c3145 : VerifiedNonhalting4 := ⟨c3145M,
  GhostNGram.check_neverHalts c3145M c3145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3145t_closed)⟩
noncomputable def c3146M : Machine 4 := unpackMachine4 14146079297
noncomputable def c3146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0fcb0fdc3c40fd33f4cccf3300cc00c0c30c3300f1
noncomputable def c3146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffffc0fc3ffcffcfc3ff0c3c33fcbff2cf0c03f
noncomputable def c3146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3146tl c3146tr
noncomputable def c3146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3146t⟩
theorem c3146tl_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146tl.values = true := by
  decide +kernel
theorem c3146tr_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146tr.values = true := by
  decide +kernel
theorem c3146t_closed : every (GhostNGram.checkLocal c3146M c3146S 1) c3146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3146tl c3146tr (by decide +kernel) c3146tl_closed c3146tr_closed
noncomputable def c3146 : VerifiedNonhalting4 := ⟨c3146M,
  GhostNGram.check_neverHalts c3146M c3146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3146t_closed)⟩
noncomputable def c3147M : Machine 4 := unpackMachine4 14466079297
noncomputable def c3147tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1303f430cc0f33000f1ccfc33ff0000c3303003cc00f0c
noncomputable def c3147tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc3fc3300fccf3f00f0c33c30f3f4cffd00fc80fc3
noncomputable def c3147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3147tl c3147tr
noncomputable def c3147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c3147t⟩
theorem c3147tl_closed : every (GhostNGram.checkLocal c3147M c3147S 2) c3147tl.values = true := by
  decide +kernel
theorem c3147tr_closed : every (GhostNGram.checkLocal c3147M c3147S 2) c3147tr.values = true := by
  decide +kernel
theorem c3147t_closed : every (GhostNGram.checkLocal c3147M c3147S 2) c3147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3147tl c3147tr (by decide +kernel) c3147tl_closed c3147tr_closed
noncomputable def c3147 : VerifiedNonhalting4 := ⟨c3147M,
  GhostNGram.check_neverHalts c3147M c3147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3147t_closed)⟩
noncomputable def c3148M : Machine 4 := unpackMachine4 14850079297
noncomputable def c3148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0fc80fdc3f4cfdf3300f100c0c3033330f1
noncomputable def c3148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffff03f0fff3ffcfccff33fcbff20fcfff3
noncomputable def c3148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3148tl c3148tr
noncomputable def c3148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3148t⟩
theorem c3148tl_closed : every (GhostNGram.checkLocal c3148M c3148S 1) c3148tl.values = true := by
  decide +kernel
theorem c3148tr_closed : every (GhostNGram.checkLocal c3148M c3148S 1) c3148tr.values = true := by
  decide +kernel
theorem c3148t_closed : every (GhostNGram.checkLocal c3148M c3148S 1) c3148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3148tl c3148tr (by decide +kernel) c3148tl_closed c3148tr_closed
noncomputable def c3148 : VerifiedNonhalting4 := ⟨c3148M,
  GhostNGram.check_neverHalts c3148M c3148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3148t_closed)⟩
noncomputable def c3149M : Machine 4 := unpackMachine4 15106079297
noncomputable def c3149t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03f00ffc30fd00fc833f303f3000f1000c330300c330c0fd
noncomputable def c3149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c3149t⟩
theorem c3149t_closed : every (GhostNGram.checkLocal c3149M c3149S 2) c3149t.values = true := by
  decide +kernel
noncomputable def c3149 : VerifiedNonhalting4 := ⟨c3149M,
  GhostNGram.check_neverHalts c3149M c3149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3149t_closed)⟩
noncomputable def c3150M : Machine 4 := unpackMachine4 15170079297
noncomputable def c3150tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x270ab6ed85cac2a000e17270a8eed85cac2a3bb6170009800383c000000006027058000180ac160000600009b6e983c
noncomputable def c3150tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1380eedbd58560000eeb40000eedbcd0000dbb6f34003b6e97950000000ca0400036e9281000e000de541380003bad
noncomputable def c3150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2957813667932) c3150tll c3150tlr
noncomputable def c3150trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5d2f99f04e0000163e158000058f000001be67c0005d2538204e0dbb6f5615836edbd500000194e080005db7483
noncomputable def c3150trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xac2b76ddb0c009ddb76c39c2b76ddb0e70a80776c3856001deade1585db7ab7002601ddb0eb0a80776c3
noncomputable def c3150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83850132135) c3150trl c3150trr
noncomputable def c3150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2291380706261) c3150tl c3150tr
noncomputable def c3150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x176dc03bb6ed1ddadba40018000), (unpackWindows 6 3 5 0x2b0ace1500270ac01380000), c3150t⟩
theorem c3150tll_closed : every (GhostNGram.checkLocal c3150M c3150S 2) c3150tll.values = true := by
  decide +kernel
theorem c3150tlr_closed : every (GhostNGram.checkLocal c3150M c3150S 2) c3150tlr.values = true := by
  decide +kernel
theorem c3150tl_closed : every (GhostNGram.checkLocal c3150M c3150S 2) c3150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2957813667932) c3150tll c3150tlr (by decide +kernel) c3150tll_closed c3150tlr_closed
theorem c3150trl_closed : every (GhostNGram.checkLocal c3150M c3150S 2) c3150trl.values = true := by
  decide +kernel
theorem c3150trr_closed : every (GhostNGram.checkLocal c3150M c3150S 2) c3150trr.values = true := by
  decide +kernel
theorem c3150tr_closed : every (GhostNGram.checkLocal c3150M c3150S 2) c3150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83850132135) c3150trl c3150trr (by decide +kernel) c3150trl_closed c3150trr_closed
theorem c3150t_closed : every (GhostNGram.checkLocal c3150M c3150S 2) c3150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2291380706261) c3150tl c3150tr (by decide +kernel) c3150tl_closed c3150tr_closed
noncomputable def c3150 : VerifiedNonhalting4 := ⟨c3150M,
  GhostNGram.check_neverHalts c3150M c3150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3150t_closed)⟩
noncomputable def c3151M : Machine 4 := unpackMachine4 14082079437
noncomputable def c3151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3f43f20fffcfc03c7c3c00c3c3033f0cfd
noncomputable def c3151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3151t⟩
theorem c3151t_closed : every (GhostNGram.checkLocal c3151M c3151S 1) c3151t.values = true := by
  decide +kernel
noncomputable def c3151 : VerifiedNonhalting4 := ⟨c3151M,
  GhostNGram.check_neverHalts c3151M c3151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3151t_closed)⟩
noncomputable def c3152M : Machine 4 := unpackMachine4 14101279457
noncomputable def c3152tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f3c33f033c00c0330f0f0f3c
noncomputable def c3152tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7cf13fc40f1fff3c31fcc4cf1
noncomputable def c3152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3152tll c3152tlr
noncomputable def c3152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff3f3bfcef3ffcce0fc8cce3ff7f3d33f7cfdfff43ce
noncomputable def c3152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3152tl c3152tr
noncomputable def c3152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3152t⟩
theorem c3152tll_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152tll.values = true := by
  decide +kernel
theorem c3152tlr_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152tlr.values = true := by
  decide +kernel
theorem c3152tl_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3152tll c3152tlr (by decide +kernel) c3152tll_closed c3152tlr_closed
theorem c3152tr_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152tr.values = true := by
  decide +kernel
theorem c3152t_closed : every (GhostNGram.checkLocal c3152M c3152S 1) c3152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3152tl c3152tr (by decide +kernel) c3152tl_closed c3152tr_closed
noncomputable def c3152 : VerifiedNonhalting4 := ⟨c3152M,
  GhostNGram.check_neverHalts c3152M c3152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3152t_closed)⟩
noncomputable def c3153M : Machine 4 := unpackMachine4 14110879457
noncomputable def c3153tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc0c3f0f0fcfc3f0f03c000c0f0f0fc3c3f03c
noncomputable def c3153tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fd0c3f4f0fdfc3f4f03dfcff3f031003c7f03d
noncomputable def c3153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c3153tll c3153tlr
noncomputable def c3153trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff3ccfff33f0c3fff0cefcff403f23c338333f
noncomputable def c3153trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffc3fff3fffff3ff00ffc33ff3cffc0fff
noncomputable def c3153tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258303) c3153trl c3153trr
noncomputable def c3153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c3153tl c3153tr
noncomputable def c3153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3153t⟩
theorem c3153tll_closed : every (GhostNGram.checkLocal c3153M c3153S 2) c3153tll.values = true := by
  decide +kernel
theorem c3153tlr_closed : every (GhostNGram.checkLocal c3153M c3153S 2) c3153tlr.values = true := by
  decide +kernel
theorem c3153tl_closed : every (GhostNGram.checkLocal c3153M c3153S 2) c3153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c3153tll c3153tlr (by decide +kernel) c3153tll_closed c3153tlr_closed
theorem c3153trl_closed : every (GhostNGram.checkLocal c3153M c3153S 2) c3153trl.values = true := by
  decide +kernel
theorem c3153trr_closed : every (GhostNGram.checkLocal c3153M c3153S 2) c3153trr.values = true := by
  decide +kernel
theorem c3153tr_closed : every (GhostNGram.checkLocal c3153M c3153S 2) c3153tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258303) c3153trl c3153trr (by decide +kernel) c3153trl_closed c3153trr_closed
theorem c3153t_closed : every (GhostNGram.checkLocal c3153M c3153S 2) c3153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c3153tl c3153tr (by decide +kernel) c3153tl_closed c3153tr_closed
noncomputable def c3153 : VerifiedNonhalting4 := ⟨c3153M,
  GhostNGram.check_neverHalts c3153M c3153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3153t_closed)⟩
noncomputable def c3154M : Machine 4 := unpackMachine4 14126879457
noncomputable def c3154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c3154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0fc8cfef3f8cff
noncomputable def c3154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3154tl c3154tr
noncomputable def c3154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3154t⟩
theorem c3154tl_closed : every (GhostNGram.checkLocal c3154M c3154S 1) c3154tl.values = true := by
  decide +kernel
theorem c3154tr_closed : every (GhostNGram.checkLocal c3154M c3154S 1) c3154tr.values = true := by
  decide +kernel
theorem c3154t_closed : every (GhostNGram.checkLocal c3154M c3154S 1) c3154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3154tl c3154tr (by decide +kernel) c3154tl_closed c3154tr_closed
noncomputable def c3154 : VerifiedNonhalting4 := ⟨c3154M,
  GhostNGram.check_neverHalts c3154M c3154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3154t_closed)⟩
noncomputable def c3155M : Machine 4 := unpackMachine4 14133279457
noncomputable def c3155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7ffcf0c40f1f3f03fc00c3c3c33f0ffc
noncomputable def c3155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffcfef3f43f233f8cff
noncomputable def c3155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3155tl c3155tr
noncomputable def c3155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3155t⟩
theorem c3155tl_closed : every (GhostNGram.checkLocal c3155M c3155S 1) c3155tl.values = true := by
  decide +kernel
theorem c3155tr_closed : every (GhostNGram.checkLocal c3155M c3155S 1) c3155tr.values = true := by
  decide +kernel
theorem c3155t_closed : every (GhostNGram.checkLocal c3155M c3155S 1) c3155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3155tl c3155tr (by decide +kernel) c3155tl_closed c3155tr_closed
noncomputable def c3155 : VerifiedNonhalting4 := ⟨c3155M,
  GhostNGram.check_neverHalts c3155M c3155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3155t_closed)⟩
noncomputable def c3156M : Machine 4 := unpackMachine4 14136479457
noncomputable def c3156tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3f430fd3c3f4f03dfc0c400f1fc0f4f3fcfc3f033fc0c3f000303c0f3f03c3c3f3f3fc
noncomputable def c3156tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffff3ff0cffcf3ff03ffff0ff0c3fcf0ff3c3f8f3fdfcff403f2fc3f803ff
noncomputable def c3156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c3156tl c3156tr
noncomputable def c3156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3156t⟩
theorem c3156tl_closed : every (GhostNGram.checkLocal c3156M c3156S 2) c3156tl.values = true := by
  decide +kernel
theorem c3156tr_closed : every (GhostNGram.checkLocal c3156M c3156S 2) c3156tr.values = true := by
  decide +kernel
theorem c3156t_closed : every (GhostNGram.checkLocal c3156M c3156S 2) c3156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c3156tl c3156tr (by decide +kernel) c3156tl_closed c3156tr_closed
noncomputable def c3156 : VerifiedNonhalting4 := ⟨c3156M,
  GhostNGram.check_neverHalts c3156M c3156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3156t_closed)⟩
noncomputable def c3157M : Machine 4 := unpackMachine4 14142879457
noncomputable def c3157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff33fbcfef3fccfd03c7c3df3f0030f0f0cfcf0c43f2
noncomputable def c3157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3157t⟩
theorem c3157t_closed : every (GhostNGram.checkLocal c3157M c3157S 1) c3157t.values = true := by
  decide +kernel
noncomputable def c3157 : VerifiedNonhalting4 := ⟨c3157M,
  GhostNGram.check_neverHalts c3157M c3157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3157t_closed)⟩
noncomputable def c3158M : Machine 4 := unpackMachine4 14101279477
noncomputable def c3158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4cfcf0c40f10cf0f3c00c0c3cf0f3f3c
noncomputable def c3158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcce33ffcff0fcbc0ef0c8cf2f3c8cce
noncomputable def c3158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3158tl c3158tr
noncomputable def c3158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3158t⟩
theorem c3158tl_closed : every (GhostNGram.checkLocal c3158M c3158S 1) c3158tl.values = true := by
  decide +kernel
theorem c3158tr_closed : every (GhostNGram.checkLocal c3158M c3158S 1) c3158tr.values = true := by
  decide +kernel
theorem c3158t_closed : every (GhostNGram.checkLocal c3158M c3158S 1) c3158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3158tl c3158tr (by decide +kernel) c3158tl_closed c3158tr_closed
noncomputable def c3158 : VerifiedNonhalting4 := ⟨c3158M,
  GhostNGram.check_neverHalts c3158M c3158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3158t_closed)⟩
noncomputable def c3159M : Machine 4 := unpackMachine4 14104479477
noncomputable def c3159tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fd3ccf7f33dfc0f400f10c0f4333d0c3f0f33cfccf3f03c000c0303c0ccf3f031
noncomputable def c3159tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff3f3fffcff033fcf0fffc3fc3cfffc338f00e3c33bf0f2fc0c8f0f200fc800ff
noncomputable def c3159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c3159tl c3159tr
noncomputable def c3159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c3159t⟩
theorem c3159tl_closed : every (GhostNGram.checkLocal c3159M c3159S 2) c3159tl.values = true := by
  decide +kernel
theorem c3159tr_closed : every (GhostNGram.checkLocal c3159M c3159S 2) c3159tr.values = true := by
  decide +kernel
theorem c3159t_closed : every (GhostNGram.checkLocal c3159M c3159S 2) c3159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c3159tl c3159tr (by decide +kernel) c3159tl_closed c3159tr_closed
noncomputable def c3159 : VerifiedNonhalting4 := ⟨c3159M,
  GhostNGram.check_neverHalts c3159M c3159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3159t_closed)⟩
noncomputable def c3160M : Machine 4 := unpackMachine4 14110879477
noncomputable def c3160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fcbc0e30fc0f100c3c3033f0cfd
noncomputable def c3160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3160t⟩
theorem c3160t_closed : every (GhostNGram.checkLocal c3160M c3160S 1) c3160t.values = true := by
  decide +kernel
noncomputable def c3160 : VerifiedNonhalting4 := ⟨c3160M,
  GhostNGram.check_neverHalts c3160M c3160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3160t_closed)⟩
noncomputable def c3161M : Machine 4 := unpackMachine4 14117279477
noncomputable def c3161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff0fcbc3e0ffc0f133f4cfc00c3c30f3f3cfd
noncomputable def c3161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3161t⟩
theorem c3161t_closed : every (GhostNGram.checkLocal c3161M c3161S 1) c3161t.values = true := by
  decide +kernel
noncomputable def c3161 : VerifiedNonhalting4 := ⟨c3161M,
  GhostNGram.check_neverHalts c3161M c3161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3161t_closed)⟩
noncomputable def c3162M : Machine 4 := unpackMachine4 14133279477
noncomputable def c3162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0fcbc3e03c403033f0cfd
noncomputable def c3162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3162t⟩
theorem c3162t_closed : every (GhostNGram.checkLocal c3162M c3162S 1) c3162t.values = true := by
  decide +kernel
noncomputable def c3162 : VerifiedNonhalting4 := ⟨c3162M,
  GhostNGram.check_neverHalts c3162M c3162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3162t_closed)⟩
noncomputable def c3163M : Machine 4 := unpackMachine4 14136479477
noncomputable def c3163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0fcbc3e03c403033f0cfd
noncomputable def c3163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3163t⟩
theorem c3163t_closed : every (GhostNGram.checkLocal c3163M c3163S 1) c3163t.values = true := by
  decide +kernel
noncomputable def c3163 : VerifiedNonhalting4 := ⟨c3163M,
  GhostNGram.check_neverHalts c3163M c3163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3163t_closed)⟩
noncomputable def c3164M : Machine 4 := unpackMachine4 14142879477
noncomputable def c3164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f133f7cfc00c3c3c33f3c31
noncomputable def c3164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c3164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3164tl c3164tr
noncomputable def c3164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3164t⟩
theorem c3164tl_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164tl.values = true := by
  decide +kernel
theorem c3164tr_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164tr.values = true := by
  decide +kernel
theorem c3164t_closed : every (GhostNGram.checkLocal c3164M c3164S 1) c3164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3164tl c3164tr (by decide +kernel) c3164tl_closed c3164tr_closed
noncomputable def c3164 : VerifiedNonhalting4 := ⟨c3164M,
  GhostNGram.check_neverHalts c3164M c3164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3164t_closed)⟩
noncomputable def c3165M : Machine 4 := unpackMachine4 14082079497
noncomputable def c3165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff0fcbc3f0ffc0f133f4cfc00c3c30f3f3cfd
noncomputable def c3165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3165t⟩
theorem c3165t_closed : every (GhostNGram.checkLocal c3165M c3165S 1) c3165t.values = true := by
  decide +kernel
noncomputable def c3165 : VerifiedNonhalting4 := ⟨c3165M,
  GhostNGram.check_neverHalts c3165M c3165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3165t_closed)⟩
noncomputable def c3166M : Machine 4 := unpackMachine4 14126879577
noncomputable def c3166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8cfdf3f43f233f3cfc00c3c30f0f00f1
noncomputable def c3166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0ff8ffefff8cff
noncomputable def c3166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3166tl c3166tr
noncomputable def c3166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3166t⟩
theorem c3166tl_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166tl.values = true := by
  decide +kernel
theorem c3166tr_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166tr.values = true := by
  decide +kernel
theorem c3166t_closed : every (GhostNGram.checkLocal c3166M c3166S 1) c3166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3166tl c3166tr (by decide +kernel) c3166tl_closed c3166tr_closed
noncomputable def c3166 : VerifiedNonhalting4 := ⟨c3166M,
  GhostNGram.check_neverHalts c3166M c3166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3166t_closed)⟩
noncomputable def c3167M : Machine 4 := unpackMachine4 16654879217
noncomputable def c3167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2f3f4c320fcb0f100c3c3103c4cfd
noncomputable def c3167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff03fffc8ccef3383ff
noncomputable def c3167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c3167tl c3167tr
noncomputable def c3167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3167t⟩
theorem c3167tl_closed : every (GhostNGram.checkLocal c3167M c3167S 1) c3167tl.values = true := by
  decide +kernel
theorem c3167tr_closed : every (GhostNGram.checkLocal c3167M c3167S 1) c3167tr.values = true := by
  decide +kernel
theorem c3167t_closed : every (GhostNGram.checkLocal c3167M c3167S 1) c3167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c3167tl c3167tr (by decide +kernel) c3167tl_closed c3167tr_closed
noncomputable def c3167 : VerifiedNonhalting4 := ⟨c3167M,
  GhostNGram.check_neverHalts c3167M c3167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3167t_closed)⟩
noncomputable def c3168M : Machine 4 := unpackMachine4 16661279477
noncomputable def c3168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c3103c7c3d0cf0f3c00c0c3cf0f3f3c
noncomputable def c3168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff338cfff3ffc0e33cbcf20fc8cce
noncomputable def c3168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3168tl c3168tr
noncomputable def c3168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3168t⟩
theorem c3168tl_closed : every (GhostNGram.checkLocal c3168M c3168S 1) c3168tl.values = true := by
  decide +kernel
theorem c3168tr_closed : every (GhostNGram.checkLocal c3168M c3168S 1) c3168tr.values = true := by
  decide +kernel
theorem c3168t_closed : every (GhostNGram.checkLocal c3168M c3168S 1) c3168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3168tl c3168tr (by decide +kernel) c3168tl_closed c3168tr_closed
noncomputable def c3168 : VerifiedNonhalting4 := ⟨c3168M,
  GhostNGram.check_neverHalts c3168M c3168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3168t_closed)⟩
noncomputable def c3169M : Machine 4 := unpackMachine4 16670879217
noncomputable def c3169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf038cf2f3c83f2f0f4cfd00c3c3103c7c32
noncomputable def c3169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffcfccfff3fc33ff338c3ff0fcf3f
noncomputable def c3169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c3169tl c3169tr
noncomputable def c3169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3169t⟩
theorem c3169tl_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169tl.values = true := by
  decide +kernel
theorem c3169tr_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169tr.values = true := by
  decide +kernel
theorem c3169t_closed : every (GhostNGram.checkLocal c3169M c3169S 1) c3169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c3169tl c3169tr (by decide +kernel) c3169tl_closed c3169tr_closed
noncomputable def c3169 : VerifiedNonhalting4 := ⟨c3169M,
  GhostNGram.check_neverHalts c3169M c3169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3169t_closed)⟩
noncomputable def c3170M : Machine 4 := unpackMachine4 16677279237
noncomputable def c3170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0fcbcf1c3c4cf133f4cccf33300c00c3030f0300f1
noncomputable def c3170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff83ffcffc3fecff8cfe3fcbff2f3f8ffe
noncomputable def c3170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3170tl c3170tr
noncomputable def c3170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3170t⟩
theorem c3170tl_closed : every (GhostNGram.checkLocal c3170M c3170S 1) c3170tl.values = true := by
  decide +kernel
theorem c3170tr_closed : every (GhostNGram.checkLocal c3170M c3170S 1) c3170tr.values = true := by
  decide +kernel
theorem c3170t_closed : every (GhostNGram.checkLocal c3170M c3170S 1) c3170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3170tl c3170tr (by decide +kernel) c3170tl_closed c3170tr_closed
noncomputable def c3170 : VerifiedNonhalting4 := ⟨c3170M,
  GhostNGram.check_neverHalts c3170M c3170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3170t_closed)⟩
noncomputable def c3171M : Machine 4 := unpackMachine4 16677279257
noncomputable def c3171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f0f4cfdf3f703100c3c30f0300f1
noncomputable def c3171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffcfe0fcbc3e33f8cff
noncomputable def c3171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3171tl c3171tr
noncomputable def c3171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3171t⟩
theorem c3171tl_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171tl.values = true := by
  decide +kernel
theorem c3171tr_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171tr.values = true := by
  decide +kernel
theorem c3171t_closed : every (GhostNGram.checkLocal c3171M c3171S 1) c3171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3171tl c3171tr (by decide +kernel) c3171tl_closed c3171tr_closed
noncomputable def c3171 : VerifiedNonhalting4 := ⟨c3171M,
  GhostNGram.check_neverHalts c3171M c3171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3171t_closed)⟩
noncomputable def c3172M : Machine 4 := unpackMachine4 16677279277
noncomputable def c3172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cfdf3f703230c40f100c0c0cf0330f1
noncomputable def c3172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3f8cfe3fcbff203fbcfe
noncomputable def c3172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3172tl c3172tr
noncomputable def c3172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3172t⟩
theorem c3172tl_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172tl.values = true := by
  decide +kernel
theorem c3172tr_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172tr.values = true := by
  decide +kernel
theorem c3172t_closed : every (GhostNGram.checkLocal c3172M c3172S 1) c3172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3172tl c3172tr (by decide +kernel) c3172tl_closed c3172tr_closed
noncomputable def c3172 : VerifiedNonhalting4 := ⟨c3172M,
  GhostNGram.check_neverHalts c3172M c3172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3172t_closed)⟩
noncomputable def c3173M : Machine 4 := unpackMachine4 16677279337
noncomputable def c3173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f43f233fbc0c00c000c30300f1
noncomputable def c3173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3173t⟩
theorem c3173t_closed : every (GhostNGram.checkLocal c3173M c3173S 1) c3173t.values = true := by
  decide +kernel
noncomputable def c3173 : VerifiedNonhalting4 := ⟨c3173M,
  GhostNGram.check_neverHalts c3173M c3173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3173t_closed)⟩
noncomputable def c3174M : Machine 4 := unpackMachine4 16677279357
noncomputable def c3174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3f230f8cfe03c4c3d00c3c30f030cfd
noncomputable def c3174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3174t⟩
theorem c3174t_closed : every (GhostNGram.checkLocal c3174M c3174S 1) c3174t.values = true := by
  decide +kernel
noncomputable def c3174 : VerifiedNonhalting4 := ⟨c3174M,
  GhostNGram.check_neverHalts c3174M c3174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3174t_closed)⟩
noncomputable def c3175M : Machine 4 := unpackMachine4 16677279377
noncomputable def c3175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fc8c3e33f80f100c3c30f030cfd
noncomputable def c3175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3175t⟩
theorem c3175t_closed : every (GhostNGram.checkLocal c3175M c3175S 1) c3175t.values = true := by
  decide +kernel
noncomputable def c3175 : VerifiedNonhalting4 := ⟨c3175M,
  GhostNGram.check_neverHalts c3175M c3175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3175t_closed)⟩
noncomputable def c3176M : Machine 4 := unpackMachine4 16677279397
noncomputable def c3176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fc3ff33fbcfe30fccfdf0cbc3100c3c0c03c43f2
noncomputable def c3176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3176t⟩
theorem c3176t_closed : every (GhostNGram.checkLocal c3176M c3176S 1) c3176t.values = true := by
  decide +kernel
noncomputable def c3176 : VerifiedNonhalting4 := ⟨c3176M,
  GhostNGram.check_neverHalts c3176M c3176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3176t_closed)⟩
noncomputable def c3177M : Machine 4 := unpackMachine4 16677279437
noncomputable def c3177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33fbcfe0ffccfdf3f7c3c00c3c3003c43f2
noncomputable def c3177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3177t⟩
theorem c3177t_closed : every (GhostNGram.checkLocal c3177M c3177S 1) c3177t.values = true := by
  decide +kernel
noncomputable def c3177 : VerifiedNonhalting4 := ⟨c3177M,
  GhostNGram.check_neverHalts c3177M c3177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3177t_closed)⟩
noncomputable def c3178M : Machine 4 := unpackMachine4 16677279457
noncomputable def c3178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fc8cfef3f80f100c3c3cf0c4cfd
noncomputable def c3178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3178t⟩
theorem c3178t_closed : every (GhostNGram.checkLocal c3178M c3178S 1) c3178t.values = true := by
  decide +kernel
noncomputable def c3178 : VerifiedNonhalting4 := ⟨c3178M,
  GhostNGram.check_neverHalts c3178M c3178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3178t_closed)⟩
noncomputable def c3179M : Machine 4 := unpackMachine4 16677279477
noncomputable def c3179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3f233fbcfe03c4cfd00c3c3cf0c7c32
noncomputable def c3179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3179t⟩
theorem c3179t_closed : every (GhostNGram.checkLocal c3179M c3179S 1) c3179t.values = true := by
  decide +kernel
noncomputable def c3179 : VerifiedNonhalting4 := ⟨c3179M,
  GhostNGram.check_neverHalts c3179M c3179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3179t_closed)⟩
noncomputable def c3180M : Machine 4 := unpackMachine4 16677279537
noncomputable def c3180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffccfe3ff8ffd0fc4cfd0fcbffc0ff0ffc33f00300fc3c3cf3f00f1
noncomputable def c3180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3180t⟩
theorem c3180t_closed : every (GhostNGram.checkLocal c3180M c3180S 1) c3180t.values = true := by
  decide +kernel
noncomputable def c3180 : VerifiedNonhalting4 := ⟨c3180M,
  GhostNGram.check_neverHalts c3180M c3180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3180t_closed)⟩
noncomputable def c3181M : Machine 4 := unpackMachine4 16677279557
noncomputable def c3181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0fc8cfe03c4030f0f0cfd
noncomputable def c3181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3181t⟩
theorem c3181t_closed : every (GhostNGram.checkLocal c3181M c3181S 1) c3181t.values = true := by
  decide +kernel
noncomputable def c3181 : VerifiedNonhalting4 := ⟨c3181M,
  GhostNGram.check_neverHalts c3181M c3181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3181t_closed)⟩
noncomputable def c3182M : Machine 4 := unpackMachine4 16677279577
noncomputable def c3182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0fc8cfe03c4030f0f0cfd
noncomputable def c3182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3182t⟩
theorem c3182t_closed : every (GhostNGram.checkLocal c3182M c3182S 1) c3182t.values = true := by
  decide +kernel
noncomputable def c3182 : VerifiedNonhalting4 := ⟨c3182M,
  GhostNGram.check_neverHalts c3182M c3182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3182t_closed)⟩
noncomputable def c3183M : Machine 4 := unpackMachine4 16677279597
noncomputable def c3183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fccfef3fbcff0fc8cfdf3f7c3c00c3c3003c7c3e
noncomputable def c3183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3183t⟩
theorem c3183t_closed : every (GhostNGram.checkLocal c3183M c3183S 1) c3183t.values = true := by
  decide +kernel
noncomputable def c3183 : VerifiedNonhalting4 := ⟨c3183M,
  GhostNGram.check_neverHalts c3183M c3183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3183t_closed)⟩
noncomputable def c3184M : Machine 4 := unpackMachine4 16686879217
noncomputable def c3184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfef3fbc3f33f7c3200c3c3103c43f2
noncomputable def c3184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3184t⟩
theorem c3184t_closed : every (GhostNGram.checkLocal c3184M c3184S 1) c3184t.values = true := by
  decide +kernel
noncomputable def c3184 : VerifiedNonhalting4 := ⟨c3184M,
  GhostNGram.check_neverHalts c3184M c3184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3184t_closed)⟩
noncomputable def c3185M : Machine 4 := unpackMachine4 16693279297
noncomputable def c3185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffccfe0fc8c3e00fc0f133f43cc00c00ccf0c4c32
noncomputable def c3185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3185t⟩
theorem c3185t_closed : every (GhostNGram.checkLocal c3185M c3185S 1) c3185t.values = true := by
  decide +kernel
noncomputable def c3185 : VerifiedNonhalting4 := ⟨c3185M,
  GhostNGram.check_neverHalts c3185M c3185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3185t_closed)⟩
noncomputable def c3186M : Machine 4 := unpackMachine4 16693279437
noncomputable def c3186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c3186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfe33f7cfd0fcbcfe
noncomputable def c3186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3186tl c3186tr
noncomputable def c3186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3186t⟩
theorem c3186tl_closed : every (GhostNGram.checkLocal c3186M c3186S 1) c3186tl.values = true := by
  decide +kernel
theorem c3186tr_closed : every (GhostNGram.checkLocal c3186M c3186S 1) c3186tr.values = true := by
  decide +kernel
theorem c3186t_closed : every (GhostNGram.checkLocal c3186M c3186S 1) c3186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3186tl c3186tr (by decide +kernel) c3186tl_closed c3186tr_closed
noncomputable def c3186 : VerifiedNonhalting4 := ⟨c3186M,
  GhostNGram.check_neverHalts c3186M c3186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3186t_closed)⟩
noncomputable def c3187M : Machine 4 := unpackMachine4 16693279497
noncomputable def c3187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdfff3c3103c43fc00c0cfcf3f0ffc
noncomputable def c3187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfff3ffcfe0fcbc3e33fbc3f
noncomputable def c3187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3187tl c3187tr
noncomputable def c3187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3187t⟩
theorem c3187tl_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187tl.values = true := by
  decide +kernel
theorem c3187tr_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187tr.values = true := by
  decide +kernel
theorem c3187t_closed : every (GhostNGram.checkLocal c3187M c3187S 1) c3187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3187tl c3187tr (by decide +kernel) c3187tl_closed c3187tr_closed
noncomputable def c3187 : VerifiedNonhalting4 := ⟨c3187M,
  GhostNGram.check_neverHalts c3187M c3187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3187t_closed)⟩
noncomputable def c3188M : Machine 4 := unpackMachine4 17995679217
noncomputable def c3188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcbff20fcbcfd00cb3f2f3c70f133c4c3100c303003c4cfd
noncomputable def c3188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3fff00cfceff383ce033b0cecf3bc3f
noncomputable def c3188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c3188tl c3188tr
noncomputable def c3188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3188t⟩
theorem c3188tl_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188tl.values = true := by
  decide +kernel
theorem c3188tr_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188tr.values = true := by
  decide +kernel
theorem c3188t_closed : every (GhostNGram.checkLocal c3188M c3188S 1) c3188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c3188tl c3188tr (by decide +kernel) c3188tl_closed c3188tr_closed
noncomputable def c3188 : VerifiedNonhalting4 := ⟨c3188M,
  GhostNGram.check_neverHalts c3188M c3188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3188t_closed)⟩
noncomputable def c3189M : Machine 4 := unpackMachine4 17998879217
noncomputable def c3189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff20f3b3f2f3f43f23fc8cf1f3c40f100c3030c3c4cfd
noncomputable def c3189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffc3f03ffc033f3bfce30ff0ff
noncomputable def c3189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c3189tl c3189tr
noncomputable def c3189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3189t⟩
theorem c3189tl_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tl.values = true := by
  decide +kernel
theorem c3189tr_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189tr.values = true := by
  decide +kernel
theorem c3189t_closed : every (GhostNGram.checkLocal c3189M c3189S 1) c3189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c3189tl c3189tr (by decide +kernel) c3189tl_closed c3189tr_closed
noncomputable def c3189 : VerifiedNonhalting4 := ⟨c3189M,
  GhostNGram.check_neverHalts c3189M c3189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3189t_closed)⟩
noncomputable def c3190M : Machine 4 := unpackMachine4 18011679217
noncomputable def c3190tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6538200015ac0e08003e2b5ac1000f8c56b04003df18ae1000e000da566f58003ba100000000601eb400001800000000ca04003d6b5ac1
noncomputable def c3190tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6d99f0026000dedc0005f18c4e9bd6000100c137800058f00018c560781378077c2e00018c60e0800056b581e00018ad60780098ef8c3e
noncomputable def c3190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 103482242) c3190tl c3190tr
noncomputable def c3190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbe303be003be315c56b5ad40018000), (unpackWindows 4 3 5 0x2609be6f58000), c3190t⟩
theorem c3190tl_closed : every (GhostNGram.checkLocal c3190M c3190S 2) c3190tl.values = true := by
  decide +kernel
theorem c3190tr_closed : every (GhostNGram.checkLocal c3190M c3190S 2) c3190tr.values = true := by
  decide +kernel
theorem c3190t_closed : every (GhostNGram.checkLocal c3190M c3190S 2) c3190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 103482242) c3190tl c3190tr (by decide +kernel) c3190tl_closed c3190tr_closed
noncomputable def c3190 : VerifiedNonhalting4 := ⟨c3190M,
  GhostNGram.check_neverHalts c3190M c3190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3190t_closed)⟩
noncomputable def c3191M : Machine 4 := unpackMachine4 18024479217
noncomputable def c3191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe33f7cfd0fc8cf100c303003c7cf1
noncomputable def c3191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffffbc03f0ffcff
noncomputable def c3191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3191tl c3191tr
noncomputable def c3191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3191t⟩
theorem c3191tl_closed : every (GhostNGram.checkLocal c3191M c3191S 1) c3191tl.values = true := by
  decide +kernel
theorem c3191tr_closed : every (GhostNGram.checkLocal c3191M c3191S 1) c3191tr.values = true := by
  decide +kernel
theorem c3191t_closed : every (GhostNGram.checkLocal c3191M c3191S 1) c3191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3191tl c3191tr (by decide +kernel) c3191tl_closed c3191tr_closed
noncomputable def c3191 : VerifiedNonhalting4 := ⟨c3191M,
  GhostNGram.check_neverHalts c3191M c3191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3191t_closed)⟩
noncomputable def c3192M : Machine 4 := unpackMachine4 18027679217
noncomputable def c3192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f3c4cfdf0c80f100c3030f0c4cf1
noncomputable def c3192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff00fc3f33fcffe33fbcfe0ffbffe
noncomputable def c3192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c3192tl c3192tr
noncomputable def c3192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3192t⟩
theorem c3192tl_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192tl.values = true := by
  decide +kernel
theorem c3192tr_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192tr.values = true := by
  decide +kernel
theorem c3192t_closed : every (GhostNGram.checkLocal c3192M c3192S 1) c3192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c3192tl c3192tr (by decide +kernel) c3192tl_closed c3192tr_closed
noncomputable def c3192 : VerifiedNonhalting4 := ⟨c3192M,
  GhostNGram.check_neverHalts c3192M c3192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3192t_closed)⟩
noncomputable def c3193M : Machine 4 := unpackMachine4 18030879217
noncomputable def c3193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33ffcfff00cffefffbc3f0fcbcf133f40f100c303033c43fe
noncomputable def c3193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3193t⟩
theorem c3193t_closed : every (GhostNGram.checkLocal c3193M c3193S 1) c3193t.values = true := by
  decide +kernel
noncomputable def c3193 : VerifiedNonhalting4 := ⟨c3193M,
  GhostNGram.check_neverHalts c3193M c3193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3193t_closed)⟩
noncomputable def c3194M : Machine 4 := unpackMachine4 18040479217
noncomputable def c3194tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1388077daeabd6000100c0000065382ec6a3bef2f40098efbcc58d5e01df6b80038003695abd6000ee862b4000018000000000601eb400001800000000ca067158003ba1
noncomputable def c3194tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x76201debbe3d88077aefec6a000df7c00e8efb8e7ec7a3bee39c0005f79ecf07637de7b5c000006d99f8d5e000163c138800058f0026000e2de3d8df79ed7
noncomputable def c3194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2685830956035) c3194tl c3194tr
noncomputable def c3194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1df601dc0018000), (unpackWindows 11 3 5 0x1d8f400ef63500271ec41d882718d5f38aeaf58000), c3194t⟩
theorem c3194tl_closed : every (GhostNGram.checkLocal c3194M c3194S 2) c3194tl.values = true := by
  decide +kernel
theorem c3194tr_closed : every (GhostNGram.checkLocal c3194M c3194S 2) c3194tr.values = true := by
  decide +kernel
theorem c3194t_closed : every (GhostNGram.checkLocal c3194M c3194S 2) c3194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2685830956035) c3194tl c3194tr (by decide +kernel) c3194tl_closed c3194tr_closed
noncomputable def c3194 : VerifiedNonhalting4 := ⟨c3194M,
  GhostNGram.check_neverHalts c3194M c3194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3194t_closed)⟩
noncomputable def c3195M : Machine 4 := unpackMachine4 18043679217
noncomputable def c3195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe33f4ffd0fc8cf100c303003c7cf1
noncomputable def c3195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffffbc03f0ffcff
noncomputable def c3195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3195tl c3195tr
noncomputable def c3195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3195t⟩
theorem c3195tl_closed : every (GhostNGram.checkLocal c3195M c3195S 1) c3195tl.values = true := by
  decide +kernel
theorem c3195tr_closed : every (GhostNGram.checkLocal c3195M c3195S 1) c3195tr.values = true := by
  decide +kernel
theorem c3195t_closed : every (GhostNGram.checkLocal c3195M c3195S 1) c3195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3195tl c3195tr (by decide +kernel) c3195tl_closed c3195tr_closed
noncomputable def c3195 : VerifiedNonhalting4 := ⟨c3195M,
  GhostNGram.check_neverHalts c3195M c3195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3195t_closed)⟩
noncomputable def c3196M : Machine 4 := unpackMachine4 18046879217
noncomputable def c3196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc00cf03f0cff8f3fefcffbf0f10c3f400f1000c3c0303c3c403f2
noncomputable def c3196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3fff00ffc33ff0c3fcf0fffc3fcf3ff
noncomputable def c3196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c3196tl c3196tr
noncomputable def c3196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3196t⟩
theorem c3196tl_closed : every (GhostNGram.checkLocal c3196M c3196S 2) c3196tl.values = true := by
  decide +kernel
theorem c3196tr_closed : every (GhostNGram.checkLocal c3196M c3196S 2) c3196tr.values = true := by
  decide +kernel
theorem c3196t_closed : every (GhostNGram.checkLocal c3196M c3196S 2) c3196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c3196tl c3196tr (by decide +kernel) c3196tl_closed c3196tr_closed
noncomputable def c3196 : VerifiedNonhalting4 := ⟨c3196M,
  GhostNGram.check_neverHalts c3196M c3196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3196t_closed)⟩
noncomputable def c3197M : Machine 4 := unpackMachine4 18133279217
noncomputable def c3197tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c733313fcc3ff30cc0c7fc303ccc3f030000c0f0303f0c3f330
noncomputable def c3197tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fdcc3f73c3dcccf73f3dccfc73ff1003c730f1cf3c7303d
noncomputable def c3197tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c3197tlll c3197tllr
noncomputable def c3197tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c332f3ccb3ffdf00cbcc323f3f7fcfdfc3f43cfdcf3f733fd
noncomputable def c3197tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cccef0f3bc30ef3c3bc0cef3fcbc00ef33c803f2f0fcbcc0e
noncomputable def c3197tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c3197tlrl c3197tlrr
noncomputable def c3197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c3197tll c3197tlr
noncomputable def c3197trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f30ffcc3ffc0cf0c3fc30cf303fcc0cfc033c00ff003ff00cff03
noncomputable def c3197trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333f3ccff3c3f3f0fffc3fcc0fcf03ffcf0cffc3fff0ff03f
noncomputable def c3197trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62403) c3197trll c3197trlr
noncomputable def c3197trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cffcf3fcf0fffc3ffccfff03fc30ffcfcfcff3fffcff30ff
noncomputable def c3197trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3fff3fff3fff0cfff33ffff3fc03fff0ffcf3ff
noncomputable def c3197trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64767) c3197trrl c3197trrr
noncomputable def c3197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258879) c3197trl c3197trr
noncomputable def c3197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249806) c3197tl c3197tr
noncomputable def c3197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0xfcfcc3f00), c3197t⟩
theorem c3197tlll_closed : every (GhostNGram.checkLocal c3197M c3197S 2) c3197tlll.values = true := by
  decide +kernel
theorem c3197tllr_closed : every (GhostNGram.checkLocal c3197M c3197S 2) c3197tllr.values = true := by
  decide +kernel
theorem c3197tll_closed : every (GhostNGram.checkLocal c3197M c3197S 2) c3197tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c3197tlll c3197tllr (by decide +kernel) c3197tlll_closed c3197tllr_closed
theorem c3197tlrl_closed : every (GhostNGram.checkLocal c3197M c3197S 2) c3197tlrl.values = true := by
  decide +kernel
theorem c3197tlrr_closed : every (GhostNGram.checkLocal c3197M c3197S 2) c3197tlrr.values = true := by
  decide +kernel
theorem c3197tlr_closed : every (GhostNGram.checkLocal c3197M c3197S 2) c3197tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c3197tlrl c3197tlrr (by decide +kernel) c3197tlrl_closed c3197tlrr_closed
theorem c3197tl_closed : every (GhostNGram.checkLocal c3197M c3197S 2) c3197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c3197tll c3197tlr (by decide +kernel) c3197tll_closed c3197tlr_closed
theorem c3197trll_closed : every (GhostNGram.checkLocal c3197M c3197S 2) c3197trll.values = true := by
  decide +kernel
theorem c3197trlr_closed : every (GhostNGram.checkLocal c3197M c3197S 2) c3197trlr.values = true := by
  decide +kernel
theorem c3197trl_closed : every (GhostNGram.checkLocal c3197M c3197S 2) c3197trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62403) c3197trll c3197trlr (by decide +kernel) c3197trll_closed c3197trlr_closed
theorem c3197trrl_closed : every (GhostNGram.checkLocal c3197M c3197S 2) c3197trrl.values = true := by
  decide +kernel
theorem c3197trrr_closed : every (GhostNGram.checkLocal c3197M c3197S 2) c3197trrr.values = true := by
  decide +kernel
theorem c3197trr_closed : every (GhostNGram.checkLocal c3197M c3197S 2) c3197trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64767) c3197trrl c3197trrr (by decide +kernel) c3197trrl_closed c3197trrr_closed
theorem c3197tr_closed : every (GhostNGram.checkLocal c3197M c3197S 2) c3197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258879) c3197trl c3197trr (by decide +kernel) c3197trl_closed c3197trr_closed
theorem c3197t_closed : every (GhostNGram.checkLocal c3197M c3197S 2) c3197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249806) c3197tl c3197tr (by decide +kernel) c3197tl_closed c3197tr_closed
noncomputable def c3197 : VerifiedNonhalting4 := ⟨c3197M,
  GhostNGram.check_neverHalts c3197M c3197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3197t_closed)⟩
noncomputable def c3198M : Machine 4 := unpackMachine4 18165279217
noncomputable def c3198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fefc00fc0323fff7fffd00fc800f10c3f7f3f0000c0f3f0cc0c43ffd
noncomputable def c3198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffc03ff0cffcf0fffc0fc30fffc3fcf3ff
noncomputable def c3198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c3198tl c3198tr
noncomputable def c3198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3198t⟩
theorem c3198tl_closed : every (GhostNGram.checkLocal c3198M c3198S 2) c3198tl.values = true := by
  decide +kernel
theorem c3198tr_closed : every (GhostNGram.checkLocal c3198M c3198S 2) c3198tr.values = true := by
  decide +kernel
theorem c3198t_closed : every (GhostNGram.checkLocal c3198M c3198S 2) c3198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c3198tl c3198tr (by decide +kernel) c3198tl_closed c3198tr_closed
noncomputable def c3198 : VerifiedNonhalting4 := ⟨c3198M,
  GhostNGram.check_neverHalts c3198M c3198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3198t_closed)⟩
noncomputable def c3199M : Machine 4 := unpackMachine4 18306079297
noncomputable def c3199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcbcfd3ff40fdfc300f133f7c0cfcc0c0c0cc003030c3c303cc0f0c
noncomputable def c3199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3ffcffcffcf0fcc30f0ff03f00f303c30ffc3
noncomputable def c3199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c3199tl c3199tr
noncomputable def c3199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3199t⟩
theorem c3199tl_closed : every (GhostNGram.checkLocal c3199M c3199S 1) c3199tl.values = true := by
  decide +kernel
theorem c3199tr_closed : every (GhostNGram.checkLocal c3199M c3199S 1) c3199tr.values = true := by
  decide +kernel
theorem c3199t_closed : every (GhostNGram.checkLocal c3199M c3199S 1) c3199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c3199tl c3199tr (by decide +kernel) c3199tl_closed c3199tr_closed
noncomputable def c3199 : VerifiedNonhalting4 := ⟨c3199M,
  GhostNGram.check_neverHalts c3199M c3199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3199t_closed)⟩
noncomputable def c3200M : Machine 4 := unpackMachine4 18306079337
noncomputable def c3200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff0ffc3f2f00fc3ff0300f100c000c3030cfd
noncomputable def c3200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3200t⟩
theorem c3200t_closed : every (GhostNGram.checkLocal c3200M c3200S 1) c3200t.values = true := by
  decide +kernel
noncomputable def c3200 : VerifiedNonhalting4 := ⟨c3200M,
  GhostNGram.check_neverHalts c3200M c3200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3200t_closed)⟩
noncomputable def c3201M : Machine 4 := unpackMachine4 18306079357
noncomputable def c3201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f43f200f4c3df0f4f0cfc30c0c00c0330f0300f1
noncomputable def c3201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cff0ffff3f03fccff30ffc3ffc0c0c3f30cf3f
noncomputable def c3201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c3201tl c3201tr
noncomputable def c3201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c3201t⟩
theorem c3201tl_closed : every (GhostNGram.checkLocal c3201M c3201S 1) c3201tl.values = true := by
  decide +kernel
theorem c3201tr_closed : every (GhostNGram.checkLocal c3201M c3201S 1) c3201tr.values = true := by
  decide +kernel
theorem c3201t_closed : every (GhostNGram.checkLocal c3201M c3201S 1) c3201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c3201tl c3201tr (by decide +kernel) c3201tl_closed c3201tr_closed
noncomputable def c3201 : VerifiedNonhalting4 := ⟨c3201M,
  GhostNGram.check_neverHalts c3201M c3201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3201t_closed)⟩
noncomputable def c3202M : Machine 4 := unpackMachine4 18306079397
noncomputable def c3202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0fccff00fcc03f00cc3f0fc80f133f4c0c00c000cf030003
noncomputable def c3202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3202t⟩
theorem c3202t_closed : every (GhostNGram.checkLocal c3202M c3202S 1) c3202t.values = true := by
  decide +kernel
noncomputable def c3202 : VerifiedNonhalting4 := ⟨c3202M,
  GhostNGram.check_neverHalts c3202M c3202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3202t_closed)⟩
noncomputable def c3203M : Machine 4 := unpackMachine4 18306079437
noncomputable def c3203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc03f0ffcfff3f40f133f4c3c00c3c30f0f03f2
noncomputable def c3203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3203t⟩
theorem c3203t_closed : every (GhostNGram.checkLocal c3203M c3203S 1) c3203t.values = true := by
  decide +kernel
noncomputable def c3203 : VerifiedNonhalting4 := ⟨c3203M,
  GhostNGram.check_neverHalts c3203M c3203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3203t_closed)⟩
noncomputable def c3204M : Machine 4 := unpackMachine4 18306079537
noncomputable def c3204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c03f030f0cfc
noncomputable def c3204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff00fc3f33f4ffd0fc8cff
noncomputable def c3204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3204tl c3204tr
noncomputable def c3204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3204t⟩
theorem c3204tl_closed : every (GhostNGram.checkLocal c3204M c3204S 1) c3204tl.values = true := by
  decide +kernel
theorem c3204tr_closed : every (GhostNGram.checkLocal c3204M c3204S 1) c3204tr.values = true := by
  decide +kernel
theorem c3204t_closed : every (GhostNGram.checkLocal c3204M c3204S 1) c3204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3204tl c3204tr (by decide +kernel) c3204tl_closed c3204tr_closed
noncomputable def c3204 : VerifiedNonhalting4 := ⟨c3204M,
  GhostNGram.check_neverHalts c3204M c3204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3204t_closed)⟩
noncomputable def c3205M : Machine 4 := unpackMachine4 18306079557
noncomputable def c3205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff43f203f4cfdf3f4f3cfcf0c3c00c0330f0f00f1
noncomputable def c3205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffff0fc3ffc0fcc30f0ff3f
noncomputable def c3205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c3205tl c3205tr
noncomputable def c3205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3205t⟩
theorem c3205tl_closed : every (GhostNGram.checkLocal c3205M c3205S 1) c3205tl.values = true := by
  decide +kernel
theorem c3205tr_closed : every (GhostNGram.checkLocal c3205M c3205S 1) c3205tr.values = true := by
  decide +kernel
theorem c3205t_closed : every (GhostNGram.checkLocal c3205M c3205S 1) c3205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c3205tl c3205tr (by decide +kernel) c3205tl_closed c3205tr_closed
noncomputable def c3205 : VerifiedNonhalting4 := ⟨c3205M,
  GhostNGram.check_neverHalts c3205M c3205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3205t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part194
