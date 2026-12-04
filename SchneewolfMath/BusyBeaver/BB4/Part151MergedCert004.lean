import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c3982M : Machine 4 := unpackMachine4 21823700677
noncomputable def c3982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd00c40f10fc4cfc00c0c3030f0ffc
noncomputable def c3982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffff8cff0ffccfe0f37c32f0fbcfe
noncomputable def c3982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c3982tl c3982tr
noncomputable def c3982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3982t⟩
theorem c3982tl_closed : every (GhostNGram.checkLocal c3982M c3982S 1) c3982tl.values = true := by
  decide +kernel
theorem c3982tr_closed : every (GhostNGram.checkLocal c3982M c3982S 1) c3982tr.values = true := by
  decide +kernel
theorem c3982t_closed : every (GhostNGram.checkLocal c3982M c3982S 1) c3982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c3982tl c3982tr (by decide +kernel) c3982tl_closed c3982tr_closed
noncomputable def c3982 : VerifiedNonhalting4 := ⟨c3982M,
  GhostNGram.check_neverHalts c3982M c3982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3982t_closed)⟩
noncomputable def c3983M : Machine 4 := unpackMachine4 21823716677
noncomputable def c3983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffffe33fbcfe03ffc320fc43cd3ff003030f0cfc03c7c3e
noncomputable def c3983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3983t⟩
theorem c3983t_closed : every (GhostNGram.checkLocal c3983M c3983S 1) c3983t.values = true := by
  decide +kernel
noncomputable def c3983 : VerifiedNonhalting4 := ⟨c3983M,
  GhostNGram.check_neverHalts c3983M c3983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3983t_closed)⟩
noncomputable def c3984M : Machine 4 := unpackMachine4 21823732677
noncomputable def c3984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32fcc80f10fc43cd3cf0cfc00c033030f0ffc
noncomputable def c3984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffffe33fc3ff33fbcfeffcbc3efcf8ffe
noncomputable def c3984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3984tl c3984tr
noncomputable def c3984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3984t⟩
theorem c3984tl_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984tl.values = true := by
  decide +kernel
theorem c3984tr_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984tr.values = true := by
  decide +kernel
theorem c3984t_closed : every (GhostNGram.checkLocal c3984M c3984S 1) c3984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3984tl c3984tr (by decide +kernel) c3984tl_closed c3984tr_closed
noncomputable def c3984 : VerifiedNonhalting4 := ⟨c3984M,
  GhostNGram.check_neverHalts c3984M c3984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3984t_closed)⟩
noncomputable def c3985M : Machine 4 := unpackMachine4 21823740677
noncomputable def c3985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff033103c4c3c00c0cf03fc0cfc
noncomputable def c3985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffcfef0cbc3e33fbffe
noncomputable def c3985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3985tl c3985tr
noncomputable def c3985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3985t⟩
theorem c3985tl_closed : every (GhostNGram.checkLocal c3985M c3985S 1) c3985tl.values = true := by
  decide +kernel
theorem c3985tr_closed : every (GhostNGram.checkLocal c3985M c3985S 1) c3985tr.values = true := by
  decide +kernel
theorem c3985t_closed : every (GhostNGram.checkLocal c3985M c3985S 1) c3985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3985tl c3985tr (by decide +kernel) c3985tl_closed c3985tr_closed
noncomputable def c3985 : VerifiedNonhalting4 := ⟨c3985M,
  GhostNGram.check_neverHalts c3985M c3985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3985t_closed)⟩
noncomputable def c3986M : Machine 4 := unpackMachine4 21823748677
noncomputable def c3986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc80f20f37c320cc8ffc03c4f3c00c0c3c33f03f1
noncomputable def c3986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcffefff8cfffcf8cfe0fcbff2f0fbcfe
noncomputable def c3986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c3986tl c3986tr
noncomputable def c3986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3986t⟩
theorem c3986tl_closed : every (GhostNGram.checkLocal c3986M c3986S 1) c3986tl.values = true := by
  decide +kernel
theorem c3986tr_closed : every (GhostNGram.checkLocal c3986M c3986S 1) c3986tr.values = true := by
  decide +kernel
theorem c3986t_closed : every (GhostNGram.checkLocal c3986M c3986S 1) c3986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c3986tl c3986tr (by decide +kernel) c3986tl_closed c3986tr_closed
noncomputable def c3986 : VerifiedNonhalting4 := ⟨c3986M,
  GhostNGram.check_neverHalts c3986M c3986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3986t_closed)⟩
noncomputable def c3987M : Machine 4 := unpackMachine4 21823772677
noncomputable def c3987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fff3fbc3e33fbffe0ff40f10fc4cfc00c0c3c3ff3c32
noncomputable def c3987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3987t⟩
theorem c3987t_closed : every (GhostNGram.checkLocal c3987M c3987S 1) c3987t.values = true := by
  decide +kernel
noncomputable def c3987 : VerifiedNonhalting4 := ⟨c3987M,
  GhostNGram.check_neverHalts c3987M c3987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3987t_closed)⟩
noncomputable def c3988M : Machine 4 := unpackMachine4 21823780677
noncomputable def c3988tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd0fc7c3d33f4ffcf0c4c3c00c3c3033f00f1
noncomputable def c3988tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff33fbcfefff7c32f0fbffe
noncomputable def c3988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3988tl c3988tr
noncomputable def c3988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3988t⟩
theorem c3988tl_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988tl.values = true := by
  decide +kernel
theorem c3988tr_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988tr.values = true := by
  decide +kernel
theorem c3988t_closed : every (GhostNGram.checkLocal c3988M c3988S 1) c3988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3988tl c3988tr (by decide +kernel) c3988tl_closed c3988tr_closed
noncomputable def c3988 : VerifiedNonhalting4 := ⟨c3988M,
  GhostNGram.check_neverHalts c3988M c3988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3988t_closed)⟩
noncomputable def c3989M : Machine 4 := unpackMachine4 21823788677
noncomputable def c3989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcffe33fbcfefffbc320fc43fd3ff003030f0cfc03c7c3e
noncomputable def c3989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3989t⟩
theorem c3989t_closed : every (GhostNGram.checkLocal c3989M c3989S 1) c3989t.values = true := by
  decide +kernel
noncomputable def c3989 : VerifiedNonhalting4 := ⟨c3989M,
  GhostNGram.check_neverHalts c3989M c3989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3989t_closed)⟩
noncomputable def c3990M : Machine 4 := unpackMachine4 21823796677
noncomputable def c3990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fff3fbc3e33fbffe0ff40f10fc4cfc00c0c3c3ff3c32
noncomputable def c3990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3990t⟩
theorem c3990t_closed : every (GhostNGram.checkLocal c3990M c3990S 1) c3990t.values = true := by
  decide +kernel
noncomputable def c3990 : VerifiedNonhalting4 := ⟨c3990M,
  GhostNGram.check_neverHalts c3990M c3990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3990t_closed)⟩
noncomputable def c3991M : Machine 4 := unpackMachine4 21823812677
noncomputable def c3991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffcfef0f8cfefff83fd03c43f133f00300fc0c3c3ff3c32
noncomputable def c3991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3991t⟩
theorem c3991t_closed : every (GhostNGram.checkLocal c3991M c3991S 1) c3991t.values = true := by
  decide +kernel
noncomputable def c3991 : VerifiedNonhalting4 := ⟨c3991M,
  GhostNGram.check_neverHalts c3991M c3991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3991t_closed)⟩
noncomputable def c3992M : Machine 4 := unpackMachine4 21823820677
noncomputable def c3992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fff3fbc3e33fbffe0ff40f10fc4cfc00c0c3c3ff3c32
noncomputable def c3992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3992t⟩
theorem c3992t_closed : every (GhostNGram.checkLocal c3992M c3992S 1) c3992t.values = true := by
  decide +kernel
noncomputable def c3992 : VerifiedNonhalting4 := ⟨c3992M,
  GhostNGram.check_neverHalts c3992M c3992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3992t_closed)⟩
noncomputable def c3993M : Machine 4 := unpackMachine4 21823828677
noncomputable def c3993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffcfef0f8cfefffbc320fc43fd3ff003030f0cfc03c43f2
noncomputable def c3993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3993t⟩
theorem c3993t_closed : every (GhostNGram.checkLocal c3993M c3993S 1) c3993t.values = true := by
  decide +kernel
noncomputable def c3993 : VerifiedNonhalting4 := ⟨c3993M,
  GhostNGram.check_neverHalts c3993M c3993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3993t_closed)⟩
noncomputable def c3994M : Machine 4 := unpackMachine4 23103684677
noncomputable def c3994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0fc8cfe03c403030f3c32
noncomputable def c3994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3994t⟩
theorem c3994t_closed : every (GhostNGram.checkLocal c3994M c3994S 1) c3994t.values = true := by
  decide +kernel
noncomputable def c3994 : VerifiedNonhalting4 := ⟨c3994M,
  GhostNGram.check_neverHalts c3994M c3994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3994t_closed)⟩
noncomputable def c3995M : Machine 4 := unpackMachine4 24767684677
noncomputable def c3995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c30ffccfef3cbff23ff80f1f0c8c3c00c03303cf3f32
noncomputable def c3995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3995t⟩
theorem c3995t_closed : every (GhostNGram.checkLocal c3995M c3995S 1) c3995t.values = true := by
  decide +kernel
noncomputable def c3995 : VerifiedNonhalting4 := ⟨c3995M,
  GhostNGram.check_neverHalts c3995M c3995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3995t_closed)⟩
noncomputable def c3996M : Machine 4 := unpackMachine4 25407684677
noncomputable def c3996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0fffffe33fbcfe0fcfc3203c43f133f00300fc0c3c3ff3c3e
noncomputable def c3996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3996t⟩
theorem c3996t_closed : every (GhostNGram.checkLocal c3996M c3996S 1) c3996t.values = true := by
  decide +kernel
noncomputable def c3996 : VerifiedNonhalting4 := ⟨c3996M,
  GhostNGram.check_neverHalts c3996M c3996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3996t_closed)⟩
noncomputable def c3997M : Machine 4 := unpackMachine4 25471684677
noncomputable def c3997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fffff8cfef3f83f3f0c80f10fc4cfc00c0c3c3ff3c3e
noncomputable def c3997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3997t⟩
theorem c3997t_closed : every (GhostNGram.checkLocal c3997M c3997S 1) c3997t.values = true := by
  decide +kernel
noncomputable def c3997 : VerifiedNonhalting4 := ⟨c3997M,
  GhostNGram.check_neverHalts c3997M c3997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3997t_closed)⟩
noncomputable def c3998M : Machine 4 := unpackMachine4 3075068677
noncomputable def c3998tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccb00323c0c8033230034030d000c0303c003c40f0d
noncomputable def c3998tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c03c303f0c30cf03fc8c0c3003c80cf200fc80cc3
noncomputable def c3998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c3998tl c3998tr
noncomputable def c3998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c3998t⟩
theorem c3998tl_closed : every (GhostNGram.checkLocal c3998M c3998S 2) c3998tl.values = true := by
  decide +kernel
theorem c3998tr_closed : every (GhostNGram.checkLocal c3998M c3998S 2) c3998tr.values = true := by
  decide +kernel
theorem c3998t_closed : every (GhostNGram.checkLocal c3998M c3998S 2) c3998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c3998tl c3998tr (by decide +kernel) c3998tl_closed c3998tr_closed
noncomputable def c3998 : VerifiedNonhalting4 := ⟨c3998M,
  GhostNGram.check_neverHalts c3998M c3998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3998t_closed)⟩
noncomputable def c3999M : Machine 4 := unpackMachine4 3779076677
noncomputable def c3999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0f3400dc0340cd00c40f100c0c3030f30f1
noncomputable def c3999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3c00f033cccf0fcf3f300cc0f3c3ccff3
noncomputable def c3999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3999tl c3999tr
noncomputable def c3999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3999t⟩
theorem c3999tl_closed : every (GhostNGram.checkLocal c3999M c3999S 1) c3999tl.values = true := by
  decide +kernel
theorem c3999tr_closed : every (GhostNGram.checkLocal c3999M c3999S 1) c3999tr.values = true := by
  decide +kernel
theorem c3999t_closed : every (GhostNGram.checkLocal c3999M c3999S 1) c3999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3999tl c3999tr (by decide +kernel) c3999tl_closed c3999tr_closed
noncomputable def c3999 : VerifiedNonhalting4 := ⟨c3999M,
  GhostNGram.check_neverHalts c3999M c3999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3999t_closed)⟩
noncomputable def c4000M : Machine 4 := unpackMachine4 2563092677
noncomputable def c4000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fcf2333fc3203370cdfccb00d3cf00f13cc003030c033030f330d
noncomputable def c4000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4000t⟩
theorem c4000t_closed : every (GhostNGram.checkLocal c4000M c4000S 1) c4000t.values = true := by
  decide +kernel
noncomputable def c4000 : VerifiedNonhalting4 := ⟨c4000M,
  GhostNGram.check_neverHalts c4000M c4000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4000t_closed)⟩
noncomputable def c4001M : Machine 4 := unpackMachine4 2819108677
noncomputable def c4001tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3200034c00d003340031000c030300c0f000f1
noncomputable def c4001tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33c030f0033c0cc33c0c803320030c000f
noncomputable def c4001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c4001tl c4001tr
noncomputable def c4001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c4001t⟩
theorem c4001tl_closed : every (GhostNGram.checkLocal c4001M c4001S 2) c4001tl.values = true := by
  decide +kernel
theorem c4001tr_closed : every (GhostNGram.checkLocal c4001M c4001S 2) c4001tr.values = true := by
  decide +kernel
theorem c4001t_closed : every (GhostNGram.checkLocal c4001M c4001S 2) c4001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c4001tl c4001tr (by decide +kernel) c4001tl_closed c4001tr_closed
noncomputable def c4001 : VerifiedNonhalting4 := ⟨c4001M,
  GhostNGram.check_neverHalts c4001M c4001S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4001t_closed)⟩
noncomputable def c4002M : Machine 4 := unpackMachine4 2947108677
noncomputable def c4002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33700d0c3730d3cf00f100c033030f000d
noncomputable def c4002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf030c0cf333ff3230cbc323ccbcf2
noncomputable def c4002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4002tl c4002tr
noncomputable def c4002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4002t⟩
theorem c4002tl_closed : every (GhostNGram.checkLocal c4002M c4002S 1) c4002tl.values = true := by
  decide +kernel
theorem c4002tr_closed : every (GhostNGram.checkLocal c4002M c4002S 1) c4002tr.values = true := by
  decide +kernel
theorem c4002t_closed : every (GhostNGram.checkLocal c4002M c4002S 1) c4002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4002tl c4002tr (by decide +kernel) c4002tl_closed c4002tr_closed
noncomputable def c4002 : VerifiedNonhalting4 := ⟨c4002M,
  GhostNGram.check_neverHalts c4002M c4002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4002t_closed)⟩
noncomputable def c4003M : Machine 4 := unpackMachine4 3011108677
noncomputable def c4003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd0f3430d003700dcc34f3c0cc4ff000c0cf030f00f1
noncomputable def c4003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfffc80c3033cf32fccbc3200c8c320ccbcf2
noncomputable def c4003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c4003tl c4003tr
noncomputable def c4003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4003t⟩
theorem c4003tl_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003tl.values = true := by
  decide +kernel
theorem c4003tr_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003tr.values = true := by
  decide +kernel
theorem c4003t_closed : every (GhostNGram.checkLocal c4003M c4003S 1) c4003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c4003tl c4003tr (by decide +kernel) c4003tl_closed c4003tr_closed
noncomputable def c4003 : VerifiedNonhalting4 := ⟨c4003M,
  GhostNGram.check_neverHalts c4003M c4003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4003t_closed)⟩
noncomputable def c4004M : Machine 4 := unpackMachine4 3075108677
noncomputable def c4004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc830dcc370cd03c400d00c0c3c3cf300d
noncomputable def c4004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf030c0cf333ff32f0c83323ccbcf2
noncomputable def c4004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4004tl c4004tr
noncomputable def c4004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4004t⟩
theorem c4004tl_closed : every (GhostNGram.checkLocal c4004M c4004S 1) c4004tl.values = true := by
  decide +kernel
theorem c4004tr_closed : every (GhostNGram.checkLocal c4004M c4004S 1) c4004tr.values = true := by
  decide +kernel
theorem c4004t_closed : every (GhostNGram.checkLocal c4004M c4004S 1) c4004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4004tl c4004tr (by decide +kernel) c4004tl_closed c4004tr_closed
noncomputable def c4004 : VerifiedNonhalting4 := ⟨c4004M,
  GhostNGram.check_neverHalts c4004M c4004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4004t_closed)⟩
noncomputable def c4005M : Machine 4 := unpackMachine4 3139108677
noncomputable def c4005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc830dcc370cd03c400d00c0c3c3cf300d
noncomputable def c4005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0c3033cccff3c8003f0c8f32fcc8303
noncomputable def c4005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4005tl c4005tr
noncomputable def c4005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4005t⟩
theorem c4005tl_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005tl.values = true := by
  decide +kernel
theorem c4005tr_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005tr.values = true := by
  decide +kernel
theorem c4005t_closed : every (GhostNGram.checkLocal c4005M c4005S 1) c4005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4005tl c4005tr (by decide +kernel) c4005tl_closed c4005tr_closed
noncomputable def c4005 : VerifiedNonhalting4 := ⟨c4005M,
  GhostNGram.check_neverHalts c4005M c4005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4005t_closed)⟩
noncomputable def c4006M : Machine 4 := unpackMachine4 3459108677
noncomputable def c4006tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c0f0f33cf0ccfc33ff0cccc33f30000c33030cf0c330f0
noncomputable def c4006tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c340c0d33034030d003c4000d330c4c33133cc4c00d
noncomputable def c4006tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c4006tll c4006tlr
noncomputable def c4006trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c323f0c830323c0c80c3230f34cfcd33c34c0cd333340032
noncomputable def c4006trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c00cf0c33c0ccf003cc300f3ccc83f323fcc83c0f
noncomputable def c4006tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c4006trl c4006trr
noncomputable def c4006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c4006tl c4006tr
noncomputable def c4006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c4006t⟩
theorem c4006tll_closed : every (GhostNGram.checkLocal c4006M c4006S 2) c4006tll.values = true := by
  decide +kernel
theorem c4006tlr_closed : every (GhostNGram.checkLocal c4006M c4006S 2) c4006tlr.values = true := by
  decide +kernel
theorem c4006tl_closed : every (GhostNGram.checkLocal c4006M c4006S 2) c4006tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c4006tll c4006tlr (by decide +kernel) c4006tll_closed c4006tlr_closed
theorem c4006trl_closed : every (GhostNGram.checkLocal c4006M c4006S 2) c4006trl.values = true := by
  decide +kernel
theorem c4006trr_closed : every (GhostNGram.checkLocal c4006M c4006S 2) c4006trr.values = true := by
  decide +kernel
theorem c4006tr_closed : every (GhostNGram.checkLocal c4006M c4006S 2) c4006tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c4006trl c4006trr (by decide +kernel) c4006trl_closed c4006trr_closed
theorem c4006t_closed : every (GhostNGram.checkLocal c4006M c4006S 2) c4006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c4006tl c4006tr (by decide +kernel) c4006tl_closed c4006tr_closed
noncomputable def c4006 : VerifiedNonhalting4 := ⟨c4006M,
  GhostNGram.check_neverHalts c4006M c4006S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4006t_closed)⟩
noncomputable def c4007M : Machine 4 := unpackMachine4 3715108677
noncomputable def c4007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333c0f3f0c83f20fcf00d00c80f100c0c3c0034c32
noncomputable def c4007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4007t⟩
theorem c4007t_closed : every (GhostNGram.checkLocal c4007M c4007S 1) c4007t.values = true := by
  decide +kernel
noncomputable def c4007 : VerifiedNonhalting4 := ⟨c4007M,
  GhostNGram.check_neverHalts c4007M c4007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4007t_closed)⟩
noncomputable def c4008M : Machine 4 := unpackMachine4 2691116677
noncomputable def c4008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccfcc0cf03300f0cdf0c8303c0340f1c3c4c3c00c0c30c0c40cd
noncomputable def c4008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4008t⟩
theorem c4008t_closed : every (GhostNGram.checkLocal c4008M c4008S 1) c4008t.values = true := by
  decide +kernel
noncomputable def c4008 : VerifiedNonhalting4 := ⟨c4008M,
  GhostNGram.check_neverHalts c4008M c4008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4008t_closed)⟩
noncomputable def c4009M : Machine 4 := unpackMachine4 2947116677
noncomputable def c4009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cccff0c8003300c00dc034c3c00c003c03c4c32
noncomputable def c4009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4009t⟩
theorem c4009t_closed : every (GhostNGram.checkLocal c4009M c4009S 1) c4009t.values = true := by
  decide +kernel
noncomputable def c4009 : VerifiedNonhalting4 := ⟨c4009M,
  GhostNGram.check_neverHalts c4009M c4009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4009t_closed)⟩
noncomputable def c4010M : Machine 4 := unpackMachine4 3011116677
noncomputable def c4010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc340f1003700d30f0f3c00c0c303cc0031
noncomputable def c4010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3033c0cccff3c8003c337c32fcc8c03
noncomputable def c4010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4010tl c4010tr
noncomputable def c4010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4010t⟩
theorem c4010tl_closed : every (GhostNGram.checkLocal c4010M c4010S 1) c4010tl.values = true := by
  decide +kernel
theorem c4010tr_closed : every (GhostNGram.checkLocal c4010M c4010S 1) c4010tr.values = true := by
  decide +kernel
theorem c4010t_closed : every (GhostNGram.checkLocal c4010M c4010S 1) c4010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4010tl c4010tr (by decide +kernel) c4010tl_closed c4010tr_closed
noncomputable def c4010 : VerifiedNonhalting4 := ⟨c4010M,
  GhostNGram.check_neverHalts c4010M c4010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4010t_closed)⟩
noncomputable def c4011M : Machine 4 := unpackMachine4 3139116677
noncomputable def c4011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330d03340f100c4331c034ff030f0f3000c0c3033c0f3c
noncomputable def c4011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cf03300c303003fcf2ffcbc320f373cdfcc8003
noncomputable def c4011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4011tl c4011tr
noncomputable def c4011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4011t⟩
theorem c4011tl_closed : every (GhostNGram.checkLocal c4011M c4011S 1) c4011tl.values = true := by
  decide +kernel
theorem c4011tr_closed : every (GhostNGram.checkLocal c4011M c4011S 1) c4011tr.values = true := by
  decide +kernel
theorem c4011t_closed : every (GhostNGram.checkLocal c4011M c4011S 1) c4011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4011tl c4011tr (by decide +kernel) c4011tl_closed c4011tr_closed
noncomputable def c4011 : VerifiedNonhalting4 := ⟨c4011M,
  GhostNGram.check_neverHalts c4011M c4011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4011t_closed)⟩
noncomputable def c4012M : Machine 4 := unpackMachine4 3267116677
noncomputable def c4012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fc3230cc30f03c700d00c3c3030f0ccd
noncomputable def c4012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4012t⟩
theorem c4012t_closed : every (GhostNGram.checkLocal c4012M c4012S 1) c4012t.values = true := by
  decide +kernel
noncomputable def c4012 : VerifiedNonhalting4 := ⟨c4012M,
  GhostNGram.check_neverHalts c4012M c4012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4012t_closed)⟩
noncomputable def c4013M : Machine 4 := unpackMachine4 3331116677
noncomputable def c4013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdc3c700d3337c3100c3c3030f00f1
noncomputable def c4013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33ff0f333f30f30cfc330c3cf0f
noncomputable def c4013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4013tl c4013tr
noncomputable def c4013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4013t⟩
theorem c4013tl_closed : every (GhostNGram.checkLocal c4013M c4013S 1) c4013tl.values = true := by
  decide +kernel
theorem c4013tr_closed : every (GhostNGram.checkLocal c4013M c4013S 1) c4013tr.values = true := by
  decide +kernel
theorem c4013t_closed : every (GhostNGram.checkLocal c4013M c4013S 1) c4013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4013tl c4013tr (by decide +kernel) c4013tl_closed c4013tr_closed
noncomputable def c4013 : VerifiedNonhalting4 := ⟨c4013M,
  GhostNGram.check_neverHalts c4013M c4013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4013t_closed)⟩
noncomputable def c4014M : Machine 4 := unpackMachine4 3651116677
noncomputable def c4014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf33333cc33fccbcf20ccf0cdcc340cd03c403030f0f3cc037c32
noncomputable def c4014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4014t⟩
theorem c4014t_closed : every (GhostNGram.checkLocal c4014M c4014S 1) c4014t.values = true := by
  decide +kernel
noncomputable def c4014 : VerifiedNonhalting4 := ⟨c4014M,
  GhostNGram.check_neverHalts c4014M c4014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4014t_closed)⟩
noncomputable def c4015M : Machine 4 := unpackMachine4 2607972677
noncomputable def c4015tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff00c0f3f3f003fc0fff03c3c3f0f0000c330300c3c0f3f0
noncomputable def c4015tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fd00ff40ff1300f7c03dffff3c03103ff03ffc3fff000f1
noncomputable def c4015tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c4015tll c4015tlr
noncomputable def c4015trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fe3cffbfffd3c0c8f0fef3ff43ffd0cff4f3fdfcff4fffd
noncomputable def c4015trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3ff0cf3cf3ff3cffc03c30cf0fff8fffeffff8f0cf
noncomputable def c4015tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c4015trl c4015trr
noncomputable def c4015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c4015tl c4015tr
noncomputable def c4015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c4015t⟩
theorem c4015tll_closed : every (GhostNGram.checkLocal c4015M c4015S 2) c4015tll.values = true := by
  decide +kernel
theorem c4015tlr_closed : every (GhostNGram.checkLocal c4015M c4015S 2) c4015tlr.values = true := by
  decide +kernel
theorem c4015tl_closed : every (GhostNGram.checkLocal c4015M c4015S 2) c4015tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c4015tll c4015tlr (by decide +kernel) c4015tll_closed c4015tlr_closed
theorem c4015trl_closed : every (GhostNGram.checkLocal c4015M c4015S 2) c4015trl.values = true := by
  decide +kernel
theorem c4015trr_closed : every (GhostNGram.checkLocal c4015M c4015S 2) c4015trr.values = true := by
  decide +kernel
theorem c4015tr_closed : every (GhostNGram.checkLocal c4015M c4015S 2) c4015tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c4015trl c4015trr (by decide +kernel) c4015trl_closed c4015trr_closed
theorem c4015t_closed : every (GhostNGram.checkLocal c4015M c4015S 2) c4015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c4015tl c4015tr (by decide +kernel) c4015tl_closed c4015tr_closed
noncomputable def c4015 : VerifiedNonhalting4 := ⟨c4015M,
  GhostNGram.check_neverHalts c4015M c4015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4015t_closed)⟩
noncomputable def c4016M : Machine 4 := unpackMachine4 2819188677
noncomputable def c4016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf033cccf0fc80f233c83c30ff703d03f40f100c0c3c00f7c32
noncomputable def c4016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4016t⟩
theorem c4016t_closed : every (GhostNGram.checkLocal c4016M c4016S 1) c4016t.values = true := by
  decide +kernel
noncomputable def c4016 : VerifiedNonhalting4 := ⟨c4016M,
  GhostNGram.check_neverHalts c4016M c4016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4016t_closed)⟩
noncomputable def c4017M : Machine 4 := unpackMachine4 2947188677
noncomputable def c4017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff733d03f70fd3cf00f100c033030f303d
noncomputable def c4017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c3333c3cf0fc8ff2fcc8cf2f3cbff2
noncomputable def c4017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4017tl c4017tr
noncomputable def c4017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4017t⟩
theorem c4017tl_closed : every (GhostNGram.checkLocal c4017M c4017S 1) c4017tl.values = true := by
  decide +kernel
theorem c4017tr_closed : every (GhostNGram.checkLocal c4017M c4017S 1) c4017tr.values = true := by
  decide +kernel
theorem c4017t_closed : every (GhostNGram.checkLocal c4017M c4017S 1) c4017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4017tl c4017tr (by decide +kernel) c4017tl_closed c4017tr_closed
noncomputable def c4017 : VerifiedNonhalting4 := ⟨c4017M,
  GhostNGram.check_neverHalts c4017M c4017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4017t_closed)⟩
noncomputable def c4018M : Machine 4 := unpackMachine4 3011188677
noncomputable def c4018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0f0cccf33c83fdf0c83f2c0f433103c4ff000c0cf030f00fd
noncomputable def c4018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4018t⟩
theorem c4018t_closed : every (GhostNGram.checkLocal c4018M c4018S 1) c4018t.values = true := by
  decide +kernel
noncomputable def c4018 : VerifiedNonhalting4 := ⟨c4018M,
  GhostNGram.check_neverHalts c4018M c4018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4018t_closed)⟩
noncomputable def c4019M : Machine 4 := unpackMachine4 3075188677
noncomputable def c4019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fdf0c80fdc3f43fd03c703d00c0c3c3cf333d
noncomputable def c4019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c0c30f0cccf0fc8ff2fcc8cf2f3cbff2
noncomputable def c4019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4019tl c4019tr
noncomputable def c4019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4019t⟩
theorem c4019tl_closed : every (GhostNGram.checkLocal c4019M c4019S 1) c4019tl.values = true := by
  decide +kernel
theorem c4019tr_closed : every (GhostNGram.checkLocal c4019M c4019S 1) c4019tr.values = true := by
  decide +kernel
theorem c4019t_closed : every (GhostNGram.checkLocal c4019M c4019S 1) c4019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4019tl c4019tr (by decide +kernel) c4019tl_closed c4019tr_closed
noncomputable def c4019 : VerifiedNonhalting4 := ⟨c4019M,
  GhostNGram.check_neverHalts c4019M c4019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4019t_closed)⟩
noncomputable def c4020M : Machine 4 := unpackMachine4 3139188677
noncomputable def c4020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fdf0c80fdc3f43fd03c703d00c0c3c3cf333d
noncomputable def c4020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3030f0cccf3fcbff233cbcf20fc8003
noncomputable def c4020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c4020tl c4020tr
noncomputable def c4020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4020t⟩
theorem c4020tl_closed : every (GhostNGram.checkLocal c4020M c4020S 1) c4020tl.values = true := by
  decide +kernel
theorem c4020tr_closed : every (GhostNGram.checkLocal c4020M c4020S 1) c4020tr.values = true := by
  decide +kernel
theorem c4020t_closed : every (GhostNGram.checkLocal c4020M c4020S 1) c4020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c4020tl c4020tr (by decide +kernel) c4020tl_closed c4020tr_closed
noncomputable def c4020 : VerifiedNonhalting4 := ⟨c4020M,
  GhostNGram.check_neverHalts c4020M c4020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4020t_closed)⟩
noncomputable def c4021M : Machine 4 := unpackMachine4 3459188677
noncomputable def c4021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cccf0f3cff233c83f20fcf3fdc3f43fdc0f403030f00f103f7c32
noncomputable def c4021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4021t⟩
theorem c4021t_closed : every (GhostNGram.checkLocal c4021M c4021S 1) c4021t.values = true := by
  decide +kernel
noncomputable def c4021 : VerifiedNonhalting4 := ⟨c4021M,
  GhostNGram.check_neverHalts c4021M c4021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4021t_closed)⟩
noncomputable def c4022M : Machine 4 := unpackMachine4 3715188677
noncomputable def c4022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333c3cf33c83f20fcc0fd0ff40f100c0c3cc0f7c32
noncomputable def c4022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4022t⟩
theorem c4022t_closed : every (GhostNGram.checkLocal c4022M c4022S 1) c4022t.values = true := by
  decide +kernel
noncomputable def c4022 : VerifiedNonhalting4 := ⟨c4022M,
  GhostNGram.check_neverHalts c4022M c4022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4022t_closed)⟩
noncomputable def c4023M : Machine 4 := unpackMachine4 2819196677
noncomputable def c4023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fdf0c803dc0f40fd00c40f100c0c3030f30f1
noncomputable def c4023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333f00f033f0cfcf0cfc3c30ccc30f0c00f
noncomputable def c4023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c4023tl c4023tr
noncomputable def c4023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4023t⟩
theorem c4023tl_closed : every (GhostNGram.checkLocal c4023M c4023S 1) c4023tl.values = true := by
  decide +kernel
theorem c4023tr_closed : every (GhostNGram.checkLocal c4023M c4023S 1) c4023tr.values = true := by
  decide +kernel
theorem c4023t_closed : every (GhostNGram.checkLocal c4023M c4023S 1) c4023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c4023tl c4023tr (by decide +kernel) c4023tl_closed c4023tr_closed
noncomputable def c4023 : VerifiedNonhalting4 := ⟨c4023M,
  GhostNGram.check_neverHalts c4023M c4023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4023t_closed)⟩
noncomputable def c4024M : Machine 4 := unpackMachine4 2947196677
noncomputable def c4024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdccf40fdc3f4f3c03c4c3c00c03300cf303d
noncomputable def c4024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3c33f0cccf3fcbff2fcc8cf2f3c8cc3
noncomputable def c4024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4024tl c4024tr
noncomputable def c4024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4024t⟩
theorem c4024tl_closed : every (GhostNGram.checkLocal c4024M c4024S 1) c4024tl.values = true := by
  decide +kernel
theorem c4024tr_closed : every (GhostNGram.checkLocal c4024M c4024S 1) c4024tr.values = true := by
  decide +kernel
theorem c4024t_closed : every (GhostNGram.checkLocal c4024M c4024S 1) c4024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4024tl c4024tr (by decide +kernel) c4024tl_closed c4024tr_closed
noncomputable def c4024 : VerifiedNonhalting4 := ⟨c4024M,
  GhostNGram.check_neverHalts c4024M c4024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4024t_closed)⟩
noncomputable def c4025M : Machine 4 := unpackMachine4 3139196677
noncomputable def c4025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ccc30c3f03d00c0c3c03c7c32
noncomputable def c4025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4025t⟩
theorem c4025t_closed : every (GhostNGram.checkLocal c4025M c4025S 1) c4025t.values = true := by
  decide +kernel
noncomputable def c4025 : VerifiedNonhalting4 := ⟨c4025M,
  GhostNGram.check_neverHalts c4025M c4025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4025t_closed)⟩
noncomputable def c4026M : Machine 4 := unpackMachine4 3459196677
noncomputable def c4026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c703d03f703100c0c3030f00f1
noncomputable def c4026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcfc0f333f3f333cfcf30fccff3
noncomputable def c4026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4026tl c4026tr
noncomputable def c4026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4026t⟩
theorem c4026tl_closed : every (GhostNGram.checkLocal c4026M c4026S 1) c4026tl.values = true := by
  decide +kernel
theorem c4026tr_closed : every (GhostNGram.checkLocal c4026M c4026S 1) c4026tr.values = true := by
  decide +kernel
theorem c4026t_closed : every (GhostNGram.checkLocal c4026M c4026S 1) c4026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4026tl c4026tr (by decide +kernel) c4026tl_closed c4026tr_closed
noncomputable def c4026 : VerifiedNonhalting4 := ⟨c4026M,
  GhostNGram.check_neverHalts c4026M c4026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4026t_closed)⟩
noncomputable def c4027M : Machine 4 := unpackMachine4 4239844677
noncomputable def c4027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f00ef3c7c32000c0f1c3c4c3c00c3030f0f0cf1
noncomputable def c4027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c4027t⟩
theorem c4027t_closed : every (GhostNGram.checkLocal c4027M c4027S 1) c4027t.values = true := by
  decide +kernel
noncomputable def c4027 : VerifiedNonhalting4 := ⟨c4027M,
  GhostNGram.check_neverHalts c4027M c4027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4027t_closed)⟩
noncomputable def c4028M : Machine 4 := unpackMachine4 4252644677
noncomputable def c4028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8c32f0c8f323cf00f100c033030f0032
noncomputable def c4028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf030c0cf333f30e003b00e0c3b0ce
noncomputable def c4028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4028tl c4028tr
noncomputable def c4028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4028t⟩
theorem c4028tl_closed : every (GhostNGram.checkLocal c4028M c4028S 1) c4028tl.values = true := by
  decide +kernel
theorem c4028tr_closed : every (GhostNGram.checkLocal c4028M c4028S 1) c4028tr.values = true := by
  decide +kernel
theorem c4028t_closed : every (GhostNGram.checkLocal c4028M c4028S 1) c4028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4028tl c4028tr (by decide +kernel) c4028tl_closed c4028tr_closed
noncomputable def c4028 : VerifiedNonhalting4 := ⟨c4028M,
  GhostNGram.check_neverHalts c4028M c4028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4028t_closed)⟩
noncomputable def c4029M : Machine 4 := unpackMachine4 4892644677
noncomputable def c4029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2fccbcf2f0c803230c8f3203c4cfc3ff0c3c00c03f03cf03f1
noncomputable def c4029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf033cccfff3bccecf380f3fc3b30e3c3bc0ec038c0e0c3b0ce
noncomputable def c4029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c4029tl c4029tr
noncomputable def c4029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4029t⟩
theorem c4029tl_closed : every (GhostNGram.checkLocal c4029M c4029S 1) c4029tl.values = true := by
  decide +kernel
theorem c4029tr_closed : every (GhostNGram.checkLocal c4029M c4029S 1) c4029tr.values = true := by
  decide +kernel
theorem c4029t_closed : every (GhostNGram.checkLocal c4029M c4029S 1) c4029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c4029tl c4029tr (by decide +kernel) c4029tl_closed c4029tr_closed
noncomputable def c4029 : VerifiedNonhalting4 := ⟨c4029M,
  GhostNGram.check_neverHalts c4029M c4029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4029t_closed)⟩
noncomputable def c4030M : Machine 4 := unpackMachine4 4956644677
noncomputable def c4030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf03cc0cf303800ec03bc0e30c83f100c8cfc00c0c3c03c7c32
noncomputable def c4030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4030t⟩
theorem c4030t_closed : every (GhostNGram.checkLocal c4030M c4030S 1) c4030t.values = true := by
  decide +kernel
noncomputable def c4030 : VerifiedNonhalting4 := ⟨c4030M,
  GhostNGram.check_neverHalts c4030M c4030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4030t_closed)⟩
noncomputable def c4031M : Machine 4 := unpackMachine4 4255844677
noncomputable def c4031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cccfc038003300cc32f0c8c3c00c003c03c400e
noncomputable def c4031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c4031t⟩
theorem c4031t_closed : every (GhostNGram.checkLocal c4031M c4031S 1) c4031t.values = true := by
  decide +kernel
noncomputable def c4031 : VerifiedNonhalting4 := ⟨c4031M,
  GhostNGram.check_neverHalts c4031M c4031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4031t_closed)⟩
noncomputable def c4032M : Machine 4 := unpackMachine4 4895844677
noncomputable def c4032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcb0f20fcbc3200cb03203c80f10ff0ffc03f00300fc0c3c33f03f1
noncomputable def c4032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c30f3c3c00f0fccff3303c0f3ff38c33f338c0ef038cce3f38cf3
noncomputable def c4032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c4032tl c4032tr
noncomputable def c4032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4032t⟩
theorem c4032tl_closed : every (GhostNGram.checkLocal c4032M c4032S 1) c4032tl.values = true := by
  decide +kernel
theorem c4032tr_closed : every (GhostNGram.checkLocal c4032M c4032S 1) c4032tr.values = true := by
  decide +kernel
theorem c4032t_closed : every (GhostNGram.checkLocal c4032M c4032S 1) c4032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c4032tl c4032tr (by decide +kernel) c4032tl_closed c4032tr_closed
noncomputable def c4032 : VerifiedNonhalting4 := ⟨c4032M,
  GhostNGram.check_neverHalts c4032M c4032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4032t_closed)⟩
noncomputable def c4033M : Machine 4 := unpackMachine4 3878388677
noncomputable def c4033tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fdfc3f7f0fc003c4c0fd0c0f030fc000c33030fc0c0f0fc
noncomputable def c4033tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3cf3fefcff830cffc0f803fe0cfc8c03e3c0f833fe
noncomputable def c4033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c4033tl c4033tr
noncomputable def c4033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3300), c4033t⟩
theorem c4033tl_closed : every (GhostNGram.checkLocal c4033M c4033S 2) c4033tl.values = true := by
  decide +kernel
theorem c4033tr_closed : every (GhostNGram.checkLocal c4033M c4033S 2) c4033tr.values = true := by
  decide +kernel
theorem c4033t_closed : every (GhostNGram.checkLocal c4033M c4033S 2) c4033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c4033tl c4033tr (by decide +kernel) c4033tl_closed c4033tr_closed
noncomputable def c4033 : VerifiedNonhalting4 := ⟨c4033M,
  GhostNGram.check_neverHalts c4033M c4033S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4033t_closed)⟩
noncomputable def c4034M : Machine 4 := unpackMachine4 3881508677
noncomputable def c4034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7c3c00c3c3030f0c31
noncomputable def c4034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3cfbf3e333c33ef337c32c0fb33e
noncomputable def c4034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4034tl c4034tr
noncomputable def c4034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4034t⟩
theorem c4034tl_closed : every (GhostNGram.checkLocal c4034M c4034S 1) c4034tl.values = true := by
  decide +kernel
theorem c4034tr_closed : every (GhostNGram.checkLocal c4034M c4034S 1) c4034tr.values = true := by
  decide +kernel
theorem c4034t_closed : every (GhostNGram.checkLocal c4034M c4034S 1) c4034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4034tl c4034tr (by decide +kernel) c4034tl_closed c4034tr_closed
noncomputable def c4034 : VerifiedNonhalting4 := ⟨c4034M,
  GhostNGram.check_neverHalts c4034M c4034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4034t_closed)⟩
noncomputable def c4035M : Machine 4 := unpackMachine4 3881588677
noncomputable def c4035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8ccff0cb03e0ff80f1c3c4c3c00c3c3030c4cfd
noncomputable def c4035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4035t⟩
theorem c4035t_closed : every (GhostNGram.checkLocal c4035M c4035S 1) c4035t.values = true := by
  decide +kernel
noncomputable def c4035 : VerifiedNonhalting4 := ⟨c4035M,
  GhostNGram.check_neverHalts c4035M c4035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4035t_closed)⟩
noncomputable def c4036M : Machine 4 := unpackMachine4 3881596677
noncomputable def c4036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f70f130f4c3100c3c3030f00f1
noncomputable def c4036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cccf0f3c0cf00fb03e03fb0cf
noncomputable def c4036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4036tl c4036tr
noncomputable def c4036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4036t⟩
theorem c4036tl_closed : every (GhostNGram.checkLocal c4036M c4036S 1) c4036tl.values = true := by
  decide +kernel
theorem c4036tr_closed : every (GhostNGram.checkLocal c4036M c4036S 1) c4036tr.values = true := by
  decide +kernel
theorem c4036t_closed : every (GhostNGram.checkLocal c4036M c4036S 1) c4036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4036tl c4036tr (by decide +kernel) c4036tl_closed c4036tr_closed
noncomputable def c4036 : VerifiedNonhalting4 := ⟨c4036M,
  GhostNGram.check_neverHalts c4036M c4036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4036t_closed)⟩
noncomputable def c4037M : Machine 4 := unpackMachine4 3894276677
noncomputable def c4037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cccfc0fbc3200fbc3e0fc4cfc03c4cf000c00f030f03cd
noncomputable def c4037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4037t⟩
theorem c4037t_closed : every (GhostNGram.checkLocal c4037M c4037S 1) c4037t.values = true := by
  decide +kernel
noncomputable def c4037 : VerifiedNonhalting4 := ⟨c4037M,
  GhostNGram.check_neverHalts c4037M c4037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4037t_closed)⟩
noncomputable def c4038M : Machine 4 := unpackMachine4 3894356677
noncomputable def c4038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc32c0f80f100c0cf030f03fd
noncomputable def c4038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4038t⟩
theorem c4038t_closed : every (GhostNGram.checkLocal c4038M c4038S 1) c4038t.values = true := by
  decide +kernel
noncomputable def c4038 : VerifiedNonhalting4 := ⟨c4038M,
  GhostNGram.check_neverHalts c4038M c4038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4038t_closed)⟩
noncomputable def c4039M : Machine 4 := unpackMachine4 4284644677
noncomputable def c4039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fcbf3233cbcf23cf00f100c033030f3c32
noncomputable def c4039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c3333c3cfc3f83fec0fb33e03fb3fe
noncomputable def c4039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4039tl c4039tr
noncomputable def c4039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4039t⟩
theorem c4039tl_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039tl.values = true := by
  decide +kernel
theorem c4039tr_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039tr.values = true := by
  decide +kernel
theorem c4039t_closed : every (GhostNGram.checkLocal c4039M c4039S 1) c4039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4039tl c4039tr (by decide +kernel) c4039tl_closed c4039tr_closed
noncomputable def c4039 : VerifiedNonhalting4 := ⟨c4039M,
  GhostNGram.check_neverHalts c4039M c4039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4039t_closed)⟩
noncomputable def c4040M : Machine 4 := unpackMachine4 4924644677
noncomputable def c4040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83f1f0c8cf233f0ffc00c03f030f00f1
noncomputable def c4040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fffe0fccccff3f83fef0f80fe33f8ffe
noncomputable def c4040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c4040tl c4040tr
noncomputable def c4040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4040t⟩
theorem c4040tl_closed : every (GhostNGram.checkLocal c4040M c4040S 1) c4040tl.values = true := by
  decide +kernel
theorem c4040tr_closed : every (GhostNGram.checkLocal c4040M c4040S 1) c4040tr.values = true := by
  decide +kernel
theorem c4040t_closed : every (GhostNGram.checkLocal c4040M c4040S 1) c4040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c4040tl c4040tr (by decide +kernel) c4040tl_closed c4040tr_closed
noncomputable def c4040 : VerifiedNonhalting4 := ⟨c4040M,
  GhostNGram.check_neverHalts c4040M c4040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4040t_closed)⟩
noncomputable def c4041M : Machine 4 := unpackMachine4 4988644677
noncomputable def c4041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fbc3233c83f23ff00f100c0c3c33f03f1
noncomputable def c4041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffff83f3333c3fe03f8cfef3f8ffe
noncomputable def c4041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4041tl c4041tr
noncomputable def c4041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4041t⟩
theorem c4041tl_closed : every (GhostNGram.checkLocal c4041M c4041S 1) c4041tl.values = true := by
  decide +kernel
theorem c4041tr_closed : every (GhostNGram.checkLocal c4041M c4041S 1) c4041tr.values = true := by
  decide +kernel
theorem c4041t_closed : every (GhostNGram.checkLocal c4041M c4041S 1) c4041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4041tl c4041tr (by decide +kernel) c4041tl_closed c4041tr_closed
noncomputable def c4041 : VerifiedNonhalting4 := ⟨c4041M,
  GhostNGram.check_neverHalts c4041M c4041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4041t_closed)⟩
noncomputable def c4042M : Machine 4 := unpackMachine4 4287844677
noncomputable def c4042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff2fcc8cf2f3c8f3c03c4c3c00c03300cf3c32
noncomputable def c4042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3c33f0cccf0ffb3feccf80fec3f8cc3
noncomputable def c4042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c4042tl c4042tr
noncomputable def c4042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4042t⟩
theorem c4042tl_closed : every (GhostNGram.checkLocal c4042M c4042S 1) c4042tl.values = true := by
  decide +kernel
theorem c4042tr_closed : every (GhostNGram.checkLocal c4042M c4042S 1) c4042tr.values = true := by
  decide +kernel
theorem c4042t_closed : every (GhostNGram.checkLocal c4042M c4042S 1) c4042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c4042tl c4042tr (by decide +kernel) c4042tl_closed c4042tr_closed
noncomputable def c4042 : VerifiedNonhalting4 := ⟨c4042M,
  GhostNGram.check_neverHalts c4042M c4042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4042t_closed)⟩
noncomputable def c4043M : Machine 4 := unpackMachine4 4927844677
noncomputable def c4043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f80fe0fc7c32c0f83fc3ff0c3c00c03f033f00f1
noncomputable def c4043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf0fccff3333cffefff83fe33fbcfecff8cf3
noncomputable def c4043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c4043tl c4043tr
noncomputable def c4043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4043t⟩
theorem c4043tl_closed : every (GhostNGram.checkLocal c4043M c4043S 1) c4043tl.values = true := by
  decide +kernel
theorem c4043tr_closed : every (GhostNGram.checkLocal c4043M c4043S 1) c4043tr.values = true := by
  decide +kernel
theorem c4043t_closed : every (GhostNGram.checkLocal c4043M c4043S 1) c4043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c4043tl c4043tr (by decide +kernel) c4043tl_closed c4043tr_closed
noncomputable def c4043 : VerifiedNonhalting4 := ⟨c4043M,
  GhostNGram.check_neverHalts c4043M c4043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4043t_closed)⟩
noncomputable def c4044M : Machine 4 := unpackMachine4 5251092677
noncomputable def c4044tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333cf0cc0303c0ccf30330000c0303000cc0c330
noncomputable def c4044tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf1c33c4ccf1f33c700f1fccf00031003c40cf1
noncomputable def c4044tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c4044tll c4044tlr
noncomputable def c4044trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300033c3cbf0f20000f00cd3f3c7fcf100334f032
noncomputable def c4044trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cf0cf3f33cf3cf3c30cf3003cc0cff033f30cf
noncomputable def c4044tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196623) c4044trl c4044trr
noncomputable def c4044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c4044tl c4044tr
noncomputable def c4044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4044t⟩
theorem c4044tll_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044tll.values = true := by
  decide +kernel
theorem c4044tlr_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044tlr.values = true := by
  decide +kernel
theorem c4044tl_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c4044tll c4044tlr (by decide +kernel) c4044tll_closed c4044tlr_closed
theorem c4044trl_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044trl.values = true := by
  decide +kernel
theorem c4044trr_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044trr.values = true := by
  decide +kernel
theorem c4044tr_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196623) c4044trl c4044trr (by decide +kernel) c4044trl_closed c4044trr_closed
theorem c4044t_closed : every (GhostNGram.checkLocal c4044M c4044S 2) c4044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c4044tl c4044tr (by decide +kernel) c4044tl_closed c4044tr_closed
noncomputable def c4044 : VerifiedNonhalting4 := ⟨c4044M,
  GhostNGram.check_neverHalts c4044M c4044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4044t_closed)⟩
noncomputable def c4045M : Machine 4 := unpackMachine4 5251108677
noncomputable def c4045tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd5ab39ce6e356acdd39b8d5aa39ce6e356aba739b8d5aa000e6e356a80739b8000000006034828000180000a000163356a8dd39b8
noncomputable def c4045tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x356acdd89e0d5ab39ba78356ae26e9e0d5aa376278356a8e6e9e0d5aaec4e6e356ae3139b8d5aa01ba78356aba6e9e0
noncomputable def c4045tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3670823877048) c4045tlll c4045tllr
noncomputable def c4045tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x21ab3a7375586ac374dd561ab4dd375586ac39cdd559a40003715d5ab8c627819a400002810000000ca061ab0073755
noncomputable def c4045tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x21ab0dd8ae186ace9bab861ab4e6eae186ad89bab861ab006eae186ad89cdd561ab3b1375586ad8c4dd561ab0e6eae1
noncomputable def c4045tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2313727457109) c4045tlrl c4045tlrr
noncomputable def c4045tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3670782609888) c4045tll c4045tlr
noncomputable def c4045trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5f0dd8c75043d39bb1d410f626ec75003c37631d410f0e6ec7586acec62b861ab6318ae12b3c01bb1d410f3a6ec75
noncomputable def c4045trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10d4e6eeda00018c63a8810d0e6eeda0434e9bbb680558000382017d37631d40043b18c7500118c631d4acd006eea2
noncomputable def c4045trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4108160117) c4045trll c4045trlr
noncomputable def c4045trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800762f00018c7500c000631d8170158000347c002bb18efa01583763be80084dd8efa0000ec63be8acd0000403
noncomputable def c4045trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x86318d7701583777dac0084dddf6b0020ec635dc10d3b18b630000ec77d0c10d0dd8b6304353762d8c10d6318b63
noncomputable def c4045trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733077299) c4045trrl c4045trrr
noncomputable def c4045tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72312352474) c4045trl c4045trr
noncomputable def c4045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2313726823137) c4045tl c4045tr
noncomputable def c4045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0xc630ec626ec0dd8c626ec4f139ce7374e639ce6e98dd300e789ba7373a6e1cdc01b80018000), (unpackWindows 8 3 5 0x434566a1ab00100158cd200028000), c4045t⟩
theorem c4045tlll_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045tlll.values = true := by
  decide +kernel
theorem c4045tllr_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045tllr.values = true := by
  decide +kernel
theorem c4045tll_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3670823877048) c4045tlll c4045tllr (by decide +kernel) c4045tlll_closed c4045tllr_closed
theorem c4045tlrl_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045tlrl.values = true := by
  decide +kernel
theorem c4045tlrr_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045tlrr.values = true := by
  decide +kernel
theorem c4045tlr_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2313727457109) c4045tlrl c4045tlrr (by decide +kernel) c4045tlrl_closed c4045tlrr_closed
theorem c4045tl_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3670782609888) c4045tll c4045tlr (by decide +kernel) c4045tll_closed c4045tlr_closed
theorem c4045trll_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045trll.values = true := by
  decide +kernel
theorem c4045trlr_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045trlr.values = true := by
  decide +kernel
theorem c4045trl_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4108160117) c4045trll c4045trlr (by decide +kernel) c4045trll_closed c4045trlr_closed
theorem c4045trrl_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045trrl.values = true := by
  decide +kernel
theorem c4045trrr_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045trrr.values = true := by
  decide +kernel
theorem c4045trr_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733077299) c4045trrl c4045trrr (by decide +kernel) c4045trrl_closed c4045trrr_closed
theorem c4045tr_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72312352474) c4045trl c4045trr (by decide +kernel) c4045trl_closed c4045trr_closed
theorem c4045t_closed : every (GhostNGram.checkLocal c4045M c4045S 2) c4045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2313726823137) c4045tl c4045tr (by decide +kernel) c4045tl_closed c4045tr_closed
noncomputable def c4045 : VerifiedNonhalting4 := ⟨c4045M,
  GhostNGram.check_neverHalts c4045M c4045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4045t_closed)⟩
noncomputable def c4046M : Machine 4 := unpackMachine4 5251116677
noncomputable def c4046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf3c0f00f0c0fc32000f30303340f1c3c4c3c00c0c3000c70cd
noncomputable def c4046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4046t⟩
theorem c4046t_closed : every (GhostNGram.checkLocal c4046M c4046S 1) c4046t.values = true := by
  decide +kernel
noncomputable def c4046 : VerifiedNonhalting4 := ⟨c4046M,
  GhostNGram.check_neverHalts c4046M c4046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4046t_closed)⟩
noncomputable def c4047M : Machine 4 := unpackMachine4 5251188677
noncomputable def c4047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c83f2c3f43fdcff40f1c3c4c3c00c0c3000c40fd
noncomputable def c4047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00f033cccfcf0cfc33fc80030f0c00f
noncomputable def c4047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4047tl c4047tr
noncomputable def c4047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c4047t⟩
theorem c4047tl_closed : every (GhostNGram.checkLocal c4047M c4047S 1) c4047tl.values = true := by
  decide +kernel
theorem c4047tr_closed : every (GhostNGram.checkLocal c4047M c4047S 1) c4047tr.values = true := by
  decide +kernel
theorem c4047t_closed : every (GhostNGram.checkLocal c4047M c4047S 1) c4047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4047tl c4047tr (by decide +kernel) c4047tl_closed c4047tr_closed
noncomputable def c4047 : VerifiedNonhalting4 := ⟨c4047M,
  GhostNGram.check_neverHalts c4047M c4047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4047t_closed)⟩
noncomputable def c4048M : Machine 4 := unpackMachine4 5251196677
noncomputable def c4048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf3f0f00f0f0fc32000f3c303f40f1c3c4c3c00c0c3000c70fd
noncomputable def c4048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4048t⟩
theorem c4048t_closed : every (GhostNGram.checkLocal c4048M c4048S 1) c4048t.values = true := by
  decide +kernel
noncomputable def c4048 : VerifiedNonhalting4 := ⟨c4048M,
  GhostNGram.check_neverHalts c4048M c4048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4048t_closed)⟩
noncomputable def c4049M : Machine 4 := unpackMachine4 5334244677
noncomputable def c4049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c7c3c00c303030f00f1
noncomputable def c4049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333c0c3f0c800e000f0c3
noncomputable def c4049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4049tl c4049tr
noncomputable def c4049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c4049t⟩
theorem c4049tl_closed : every (GhostNGram.checkLocal c4049M c4049S 1) c4049tl.values = true := by
  decide +kernel
theorem c4049tr_closed : every (GhostNGram.checkLocal c4049M c4049S 1) c4049tr.values = true := by
  decide +kernel
theorem c4049t_closed : every (GhostNGram.checkLocal c4049M c4049S 1) c4049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4049tl c4049tr (by decide +kernel) c4049tl_closed c4049tr_closed
noncomputable def c4049 : VerifiedNonhalting4 := ⟨c4049M,
  GhostNGram.check_neverHalts c4049M c4049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4049t_closed)⟩
noncomputable def c4050M : Machine 4 := unpackMachine4 5366244677
noncomputable def c4050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc40f1c3c43f130f0cfc00c00f0c3c3cfc
noncomputable def c4050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33f0c3c03cccff0f800300cbc3200f80c3
noncomputable def c4050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4050tl c4050tr
noncomputable def c4050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4050t⟩
theorem c4050tl_closed : every (GhostNGram.checkLocal c4050M c4050S 1) c4050tl.values = true := by
  decide +kernel
theorem c4050tr_closed : every (GhostNGram.checkLocal c4050M c4050S 1) c4050tr.values = true := by
  decide +kernel
theorem c4050t_closed : every (GhostNGram.checkLocal c4050M c4050S 1) c4050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4050tl c4050tr (by decide +kernel) c4050tl_closed c4050tr_closed
noncomputable def c4050 : VerifiedNonhalting4 := ⟨c4050M,
  GhostNGram.check_neverHalts c4050M c4050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4050t_closed)⟩
noncomputable def c4051M : Machine 4 := unpackMachine4 5507044677
noncomputable def c4051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c003f3c7c32c03c0f1c3c4c3c00c3030f0f0cf1
noncomputable def c4051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c4051t⟩
theorem c4051t_closed : every (GhostNGram.checkLocal c4051M c4051S 1) c4051t.values = true := by
  decide +kernel
noncomputable def c4051 : VerifiedNonhalting4 := ⟨c4051M,
  GhostNGram.check_neverHalts c4051M c4051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4051t_closed)⟩
noncomputable def c4052M : Machine 4 := unpackMachine4 5571092677
noncomputable def c4052tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf333c3fc0c3cf0f0f30fcc033000c0c30ccc0cf0
noncomputable def c4052tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccd33c7cf1033733103c7031fcf00310cc70f1
noncomputable def c4052tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c4052tll c4052tlr
noncomputable def c4052trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c3ffc80030c0ccf2f3cbc320f373cdfcc8ff2
noncomputable def c4052trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf033f0cfc03c30fcc3cccf
noncomputable def c4052tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c4052trl c4052trr
noncomputable def c4052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4052tl c4052tr
noncomputable def c4052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c4052t⟩
theorem c4052tll_closed : every (GhostNGram.checkLocal c4052M c4052S 1) c4052tll.values = true := by
  decide +kernel
theorem c4052tlr_closed : every (GhostNGram.checkLocal c4052M c4052S 1) c4052tlr.values = true := by
  decide +kernel
theorem c4052tl_closed : every (GhostNGram.checkLocal c4052M c4052S 1) c4052tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c4052tll c4052tlr (by decide +kernel) c4052tll_closed c4052tlr_closed
theorem c4052trl_closed : every (GhostNGram.checkLocal c4052M c4052S 1) c4052trl.values = true := by
  decide +kernel
theorem c4052trr_closed : every (GhostNGram.checkLocal c4052M c4052S 1) c4052trr.values = true := by
  decide +kernel
theorem c4052tr_closed : every (GhostNGram.checkLocal c4052M c4052S 1) c4052tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c4052trl c4052trr (by decide +kernel) c4052trl_closed c4052trr_closed
theorem c4052t_closed : every (GhostNGram.checkLocal c4052M c4052S 1) c4052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4052tl c4052tr (by decide +kernel) c4052tl_closed c4052tr_closed
noncomputable def c4052 : VerifiedNonhalting4 := ⟨c4052M,
  GhostNGram.check_neverHalts c4052M c4052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4052t_closed)⟩
noncomputable def c4053M : Machine 4 := unpackMachine4 5571108677
noncomputable def c4053tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd00f340f31300c40331003c433f00ffc030f0000c330300f3c0303c
noncomputable def c4053tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf0333c030f03f0cc00f03c3c00c30330c0f323c0c83332c000c03c3
noncomputable def c4053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c4053tl c4053tr
noncomputable def c4053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c4053t⟩
theorem c4053tl_closed : every (GhostNGram.checkLocal c4053M c4053S 2) c4053tl.values = true := by
  decide +kernel
theorem c4053tr_closed : every (GhostNGram.checkLocal c4053M c4053S 2) c4053tr.values = true := by
  decide +kernel
theorem c4053t_closed : every (GhostNGram.checkLocal c4053M c4053S 2) c4053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c4053tl c4053tr (by decide +kernel) c4053tl_closed c4053tr_closed
noncomputable def c4053 : VerifiedNonhalting4 := ⟨c4053M,
  GhostNGram.check_neverHalts c4053M c4053S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4053t_closed)⟩
noncomputable def c4054M : Machine 4 := unpackMachine4 5571188677
noncomputable def c4054tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fd03ff400f1300c40f31003f43ff00c0f33030000c030300cfc00031
noncomputable def c4054tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf3003c00cf0c33f000303f0c0ff200fc833f20000c000f
noncomputable def c4054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c4054tl c4054tr
noncomputable def c4054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c4054t⟩
theorem c4054tl_closed : every (GhostNGram.checkLocal c4054M c4054S 2) c4054tl.values = true := by
  decide +kernel
theorem c4054tr_closed : every (GhostNGram.checkLocal c4054M c4054S 2) c4054tr.values = true := by
  decide +kernel
theorem c4054t_closed : every (GhostNGram.checkLocal c4054M c4054S 2) c4054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c4054tl c4054tr (by decide +kernel) c4054tl_closed c4054tr_closed
noncomputable def c4054 : VerifiedNonhalting4 := ⟨c4054M,
  GhostNGram.check_neverHalts c4054M c4054S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4054t_closed)⟩
noncomputable def c4055M : Machine 4 := unpackMachine4 5641444677
noncomputable def c4055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c830e3cc8332cccbf32c0cb0f100c8f3c00c0c3c03c7c32
noncomputable def c4055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c0cf0c3f30fc33ccc3003c0c3000c303c30f00f
noncomputable def c4055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c4055tl c4055tr
noncomputable def c4055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c4055t⟩
theorem c4055tl_closed : every (GhostNGram.checkLocal c4055M c4055S 1) c4055tl.values = true := by
  decide +kernel
theorem c4055tr_closed : every (GhostNGram.checkLocal c4055M c4055S 1) c4055tr.values = true := by
  decide +kernel
theorem c4055t_closed : every (GhostNGram.checkLocal c4055M c4055S 1) c4055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c4055tl c4055tr (by decide +kernel) c4055tl_closed c4055tr_closed
noncomputable def c4055 : VerifiedNonhalting4 := ⟨c4055M,
  GhostNGram.check_neverHalts c4055M c4055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4055t_closed)⟩
noncomputable def c4056M : Machine 4 := unpackMachine4 5654244677
noncomputable def c4056tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc8030e330c8fc3230cc800f1300c8303c000c00c300f0f0f032
noncomputable def c4056tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cc00f3303cc30f0c30f0cc3c300f0303c030c3cc3
noncomputable def c4056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c4056tl c4056tr
noncomputable def c4056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c4056t⟩
theorem c4056tl_closed : every (GhostNGram.checkLocal c4056M c4056S 2) c4056tl.values = true := by
  decide +kernel
theorem c4056tr_closed : every (GhostNGram.checkLocal c4056M c4056S 2) c4056tr.values = true := by
  decide +kernel
theorem c4056t_closed : every (GhostNGram.checkLocal c4056M c4056S 2) c4056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c4056tl c4056tr (by decide +kernel) c4056tl_closed c4056tr_closed
noncomputable def c4056 : VerifiedNonhalting4 := ⟨c4056M,
  GhostNGram.check_neverHalts c4056M c4056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4056t_closed)⟩
noncomputable def c4057M : Machine 4 := unpackMachine4 5673444677
noncomputable def c4057tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c4f3c00c0c3cf0f3f3c
noncomputable def c4057tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfbf32f3cb332c0cbc320cc8f32
noncomputable def c4057tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4057tll c4057tlr
noncomputable def c4057trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc30ccc3f30c3033cfbf3e000c0c3
noncomputable def c4057trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3f0cf0c3f30f033cccf
noncomputable def c4057tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c4057trl c4057trr
noncomputable def c4057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c4057tl c4057tr
noncomputable def c4057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c4057t⟩
theorem c4057tll_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057tll.values = true := by
  decide +kernel
theorem c4057tlr_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057tlr.values = true := by
  decide +kernel
theorem c4057tl_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4057tll c4057tlr (by decide +kernel) c4057tll_closed c4057tlr_closed
theorem c4057trl_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057trl.values = true := by
  decide +kernel
theorem c4057trr_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057trr.values = true := by
  decide +kernel
theorem c4057tr_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c4057trl c4057trr (by decide +kernel) c4057trl_closed c4057trr_closed
theorem c4057t_closed : every (GhostNGram.checkLocal c4057M c4057S 1) c4057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c4057tl c4057tr (by decide +kernel) c4057tl_closed c4057tr_closed
noncomputable def c4057 : VerifiedNonhalting4 := ⟨c4057M,
  GhostNGram.check_neverHalts c4057M c4057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4057t_closed)⟩
noncomputable def c4058M : Machine 4 := unpackMachine4 5686244677
noncomputable def c4058t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33c30c33003cf33e3c0f8033ec000cc032003c403f10c3f00030033c0303c0f3f0f032
noncomputable def c4058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c4058t⟩
theorem c4058t_closed : every (GhostNGram.checkLocal c4058M c4058S 2) c4058t.values = true := by
  decide +kernel
noncomputable def c4058 : VerifiedNonhalting4 := ⟨c4058M,
  GhostNGram.check_neverHalts c4058M c4058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4058t_closed)⟩
noncomputable def c4059M : Machine 4 := unpackMachine4 5689444677
noncomputable def c4059tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8df1e58002e37cdb2000083a0e0800070e838200018df0e0800000032810001be3ca04002a37cabc00000000600002800058c000b8df2af00558000382
noncomputable def c4059tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1be1d00c0006f9b817016bbc6efc8ac900004030000741d00cac96378dca016a046efc8ac92378dca2b2400637280082378dca00218de372805a831bbf2
noncomputable def c4059tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085485514) c4059tll c4059tlr
noncomputable def c4059trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x159bc6e57d9290000c63000b8ddd95c056011b95f01580c6e57c056031be4b0159bc6f92c002811be3364a4000308c002800762f0001bc6f90c002a377657
noncomputable def c4059trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x109031bc730425bc6f1cc008237c96f00218df25bc109011bc732b2400625bcac9237896f64a40c6f18d9296f1bc632b2400225bcac9637896f
noncomputable def c4059tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1728993934435) c4059trl c4059trr
noncomputable def c4059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085451551) c4059tl c4059tr
noncomputable def c4059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x31be237cde360c6c08de37846f0006387420e80011be1ce838000), (unpackWindows 5 3 5 0x1592002002b00028000), c4059t⟩
theorem c4059tll_closed : every (GhostNGram.checkLocal c4059M c4059S 2) c4059tll.values = true := by
  decide +kernel
theorem c4059tlr_closed : every (GhostNGram.checkLocal c4059M c4059S 2) c4059tlr.values = true := by
  decide +kernel
theorem c4059tl_closed : every (GhostNGram.checkLocal c4059M c4059S 2) c4059tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085485514) c4059tll c4059tlr (by decide +kernel) c4059tll_closed c4059tlr_closed
theorem c4059trl_closed : every (GhostNGram.checkLocal c4059M c4059S 2) c4059trl.values = true := by
  decide +kernel
theorem c4059trr_closed : every (GhostNGram.checkLocal c4059M c4059S 2) c4059trr.values = true := by
  decide +kernel
theorem c4059tr_closed : every (GhostNGram.checkLocal c4059M c4059S 2) c4059tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1728993934435) c4059trl c4059trr (by decide +kernel) c4059trl_closed c4059trr_closed
theorem c4059t_closed : every (GhostNGram.checkLocal c4059M c4059S 2) c4059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085451551) c4059tl c4059tr (by decide +kernel) c4059tl_closed c4059tr_closed
noncomputable def c4059 : VerifiedNonhalting4 := ⟨c4059M,
  GhostNGram.check_neverHalts c4059M c4059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4059t_closed)⟩
noncomputable def c4060M : Machine 4 := unpackMachine4 5827092677
noncomputable def c4060tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333cf0cc0303c0ccf30330000c0303000cc0c330
noncomputable def c4060tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf1333c7ccf10f3c40cf1fccf000f1c03c70cf1
noncomputable def c4060tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c4060tll c4060tlr
noncomputable def c4060trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000ffc3c80033c00ccf032ff3c400cdc0334f0f2
noncomputable def c4060trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3f30cf3033fc0cf0c33c33cf
noncomputable def c4060tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49167) c4060trl c4060trr
noncomputable def c4060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c4060tl c4060tr
noncomputable def c4060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4060t⟩
theorem c4060tll_closed : every (GhostNGram.checkLocal c4060M c4060S 2) c4060tll.values = true := by
  decide +kernel
theorem c4060tlr_closed : every (GhostNGram.checkLocal c4060M c4060S 2) c4060tlr.values = true := by
  decide +kernel
theorem c4060tl_closed : every (GhostNGram.checkLocal c4060M c4060S 2) c4060tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c4060tll c4060tlr (by decide +kernel) c4060tll_closed c4060tlr_closed
theorem c4060trl_closed : every (GhostNGram.checkLocal c4060M c4060S 2) c4060trl.values = true := by
  decide +kernel
theorem c4060trr_closed : every (GhostNGram.checkLocal c4060M c4060S 2) c4060trr.values = true := by
  decide +kernel
theorem c4060tr_closed : every (GhostNGram.checkLocal c4060M c4060S 2) c4060tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49167) c4060trl c4060trr (by decide +kernel) c4060trl_closed c4060trr_closed
theorem c4060t_closed : every (GhostNGram.checkLocal c4060M c4060S 2) c4060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c4060tl c4060tr (by decide +kernel) c4060tl_closed c4060tr_closed
noncomputable def c4060 : VerifiedNonhalting4 := ⟨c4060M,
  GhostNGram.check_neverHalts c4060M c4060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4060t_closed)⟩
noncomputable def c4061M : Machine 4 := unpackMachine4 5827108677
noncomputable def c4061tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f13ccf3f33c003c4333c000c030300c0f3333c
noncomputable def c4061tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0cc8f0f2fc3cb0332c0334f03200cc8c332
noncomputable def c4061tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c4061tll c4061tlr
noncomputable def c4061trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000fcf3ccfcf3ff3cfccf3033cf0cf3333cc3cf3
noncomputable def c4061trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3f30cf3033fc0cf0c33c33cf
noncomputable def c4061tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49167) c4061trl c4061trr
noncomputable def c4061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c4061tl c4061tr
noncomputable def c4061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4061t⟩
theorem c4061tll_closed : every (GhostNGram.checkLocal c4061M c4061S 2) c4061tll.values = true := by
  decide +kernel
theorem c4061tlr_closed : every (GhostNGram.checkLocal c4061M c4061S 2) c4061tlr.values = true := by
  decide +kernel
theorem c4061tl_closed : every (GhostNGram.checkLocal c4061M c4061S 2) c4061tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c4061tll c4061tlr (by decide +kernel) c4061tll_closed c4061tlr_closed
theorem c4061trl_closed : every (GhostNGram.checkLocal c4061M c4061S 2) c4061trl.values = true := by
  decide +kernel
theorem c4061trr_closed : every (GhostNGram.checkLocal c4061M c4061S 2) c4061trr.values = true := by
  decide +kernel
theorem c4061tr_closed : every (GhostNGram.checkLocal c4061M c4061S 2) c4061tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49167) c4061trl c4061trr (by decide +kernel) c4061trl_closed c4061trr_closed
theorem c4061t_closed : every (GhostNGram.checkLocal c4061M c4061S 2) c4061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c4061tl c4061tr (by decide +kernel) c4061tl_closed c4061tr_closed
noncomputable def c4061 : VerifiedNonhalting4 := ⟨c4061M,
  GhostNGram.check_neverHalts c4061M c4061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4061t_closed)⟩
noncomputable def c4062M : Machine 4 := unpackMachine4 5891092677
noncomputable def c4062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd30c40f1c3c433c00c3c3030f333c
noncomputable def c4062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cccf0f3f00f33c8033003c0cf
noncomputable def c4062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4062tl c4062tr
noncomputable def c4062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4062t⟩
theorem c4062tl_closed : every (GhostNGram.checkLocal c4062M c4062S 1) c4062tl.values = true := by
  decide +kernel
theorem c4062tr_closed : every (GhostNGram.checkLocal c4062M c4062S 1) c4062tr.values = true := by
  decide +kernel
theorem c4062t_closed : every (GhostNGram.checkLocal c4062M c4062S 1) c4062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4062tl c4062tr (by decide +kernel) c4062tl_closed c4062tr_closed
noncomputable def c4062 : VerifiedNonhalting4 := ⟨c4062M,
  GhostNGram.check_neverHalts c4062M c4062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4062t_closed)⟩
noncomputable def c4063M : Machine 4 := unpackMachine4 5891116677
noncomputable def c4063t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c30fcc3c00f00cc0f3c03cccdc3c4c0d30c4030f0c0c3c03c7c32
noncomputable def c4063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4063t⟩
theorem c4063t_closed : every (GhostNGram.checkLocal c4063M c4063S 1) c4063t.values = true := by
  decide +kernel
noncomputable def c4063 : VerifiedNonhalting4 := ⟨c4063M,
  GhostNGram.check_neverHalts c4063M c4063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4063t_closed)⟩
noncomputable def c4064M : Machine 4 := unpackMachine4 5891196677
noncomputable def c4064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cf333c3cfc03c033003c0cf33f40f1c3c4c3c00c3c3030c7c32
noncomputable def c4064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4064t⟩
theorem c4064t_closed : every (GhostNGram.checkLocal c4064M c4064S 1) c4064t.values = true := by
  decide +kernel
noncomputable def c4064 : VerifiedNonhalting4 := ⟨c4064M,
  GhostNGram.check_neverHalts c4064M c4064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4064t_closed)⟩
noncomputable def c4065M : Machine 4 := unpackMachine4 6150244677
noncomputable def c4065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c4cfcf3f00f1c3c0c3c00c303003c3c3c
noncomputable def c4065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c033c03cccfffc7c320fc73f13fc7c0e
noncomputable def c4065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c4065tl c4065tr
noncomputable def c4065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4065t⟩
theorem c4065tl_closed : every (GhostNGram.checkLocal c4065M c4065S 1) c4065tl.values = true := by
  decide +kernel
theorem c4065tr_closed : every (GhostNGram.checkLocal c4065M c4065S 1) c4065tr.values = true := by
  decide +kernel
theorem c4065t_closed : every (GhostNGram.checkLocal c4065M c4065S 1) c4065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c4065tl c4065tr (by decide +kernel) c4065tl_closed c4065tr_closed
noncomputable def c4065 : VerifiedNonhalting4 := ⟨c4065M,
  GhostNGram.check_neverHalts c4065M c4065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4065t_closed)⟩
noncomputable def c4066M : Machine 4 := unpackMachine4 6166244677
noncomputable def c4066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f133f3cfc03c4c3c00c00f0c3c3c3c
noncomputable def c4066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf00cf00f333fc32cfc4ff1ffc7c0e
noncomputable def c4066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4066tl c4066tr
noncomputable def c4066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4066t⟩
theorem c4066tl_closed : every (GhostNGram.checkLocal c4066M c4066S 1) c4066tl.values = true := by
  decide +kernel
theorem c4066tr_closed : every (GhostNGram.checkLocal c4066M c4066S 1) c4066tr.values = true := by
  decide +kernel
theorem c4066t_closed : every (GhostNGram.checkLocal c4066M c4066S 1) c4066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4066tl c4066tr (by decide +kernel) c4066tl_closed c4066tr_closed
noncomputable def c4066 : VerifiedNonhalting4 := ⟨c4066M,
  GhostNGram.check_neverHalts c4066M c4066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4066t_closed)⟩
noncomputable def c4067M : Machine 4 := unpackMachine4 6172644677
noncomputable def c4067tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc3cff03c3c3c3f0fcfc00fc0c3f0000c0c0f0333c0303c
noncomputable def c4067tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c038f33200038300e000c8f0320cfc40ff10ffc4fc32
noncomputable def c4067tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c4067tll c4067tlr
noncomputable def c4067trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcceff33bf30e3c33bf0ceff038330e030383c0e3f038f30e
noncomputable def c4067trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33ccc0f30c3c30cfc03cf0cf3c30cf0333003ccc00f
noncomputable def c4067tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c4067trl c4067trr
noncomputable def c4067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c4067tl c4067tr
noncomputable def c4067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c4067t⟩
theorem c4067tll_closed : every (GhostNGram.checkLocal c4067M c4067S 2) c4067tll.values = true := by
  decide +kernel
theorem c4067tlr_closed : every (GhostNGram.checkLocal c4067M c4067S 2) c4067tlr.values = true := by
  decide +kernel
theorem c4067tl_closed : every (GhostNGram.checkLocal c4067M c4067S 2) c4067tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c4067tll c4067tlr (by decide +kernel) c4067tll_closed c4067tlr_closed
theorem c4067trl_closed : every (GhostNGram.checkLocal c4067M c4067S 2) c4067trl.values = true := by
  decide +kernel
theorem c4067trr_closed : every (GhostNGram.checkLocal c4067M c4067S 2) c4067trr.values = true := by
  decide +kernel
theorem c4067tr_closed : every (GhostNGram.checkLocal c4067M c4067S 2) c4067tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c4067trl c4067trr (by decide +kernel) c4067trl_closed c4067trr_closed
theorem c4067t_closed : every (GhostNGram.checkLocal c4067M c4067S 2) c4067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c4067tl c4067tr (by decide +kernel) c4067tl_closed c4067tr_closed
noncomputable def c4067 : VerifiedNonhalting4 := ⟨c4067M,
  GhostNGram.check_neverHalts c4067M c4067S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4067t_closed)⟩
noncomputable def c4068M : Machine 4 := unpackMachine4 6188644677
noncomputable def c4068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f3f00f1c3c4c3c00c00f0c3c0cfc
noncomputable def c4068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fc3e3fc7ff1f0c8033
noncomputable def c4068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c4068tl c4068tr
noncomputable def c4068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4068t⟩
theorem c4068tl_closed : every (GhostNGram.checkLocal c4068M c4068S 1) c4068tl.values = true := by
  decide +kernel
theorem c4068tr_closed : every (GhostNGram.checkLocal c4068M c4068S 1) c4068tr.values = true := by
  decide +kernel
theorem c4068t_closed : every (GhostNGram.checkLocal c4068M c4068S 1) c4068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c4068tl c4068tr (by decide +kernel) c4068tl_closed c4068tr_closed
noncomputable def c4068 : VerifiedNonhalting4 := ⟨c4068M,
  GhostNGram.check_neverHalts c4068M c4068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4068t_closed)⟩
noncomputable def c4069M : Machine 4 := unpackMachine4 6191844677
noncomputable def c4069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f3f00f1c3c4c3c00c00f0c3c0cfc
noncomputable def c4069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0cf00f333fc3e3fc7ff1f0c8033
noncomputable def c4069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c4069tl c4069tr
noncomputable def c4069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4069t⟩
theorem c4069tl_closed : every (GhostNGram.checkLocal c4069M c4069S 1) c4069tl.values = true := by
  decide +kernel
theorem c4069tr_closed : every (GhostNGram.checkLocal c4069M c4069S 1) c4069tr.values = true := by
  decide +kernel
theorem c4069t_closed : every (GhostNGram.checkLocal c4069M c4069S 1) c4069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c4069tl c4069tr (by decide +kernel) c4069tl_closed c4069tr_closed
noncomputable def c4069 : VerifiedNonhalting4 := ⟨c4069M,
  GhostNGram.check_neverHalts c4069M c4069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4069t_closed)⟩
noncomputable def c4070M : Machine 4 := unpackMachine4 6198244677
noncomputable def c4070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f3f00f1c3c4c3c00c00f0c3c0cfc
noncomputable def c4070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fc3e3fc7ff1f0c8033
noncomputable def c4070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c4070tl c4070tr
noncomputable def c4070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4070t⟩
theorem c4070tl_closed : every (GhostNGram.checkLocal c4070M c4070S 1) c4070tl.values = true := by
  decide +kernel
theorem c4070tr_closed : every (GhostNGram.checkLocal c4070M c4070S 1) c4070tr.values = true := by
  decide +kernel
theorem c4070t_closed : every (GhostNGram.checkLocal c4070M c4070S 1) c4070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c4070tl c4070tr (by decide +kernel) c4070tl_closed c4070tr_closed
noncomputable def c4070 : VerifiedNonhalting4 := ⟨c4070M,
  GhostNGram.check_neverHalts c4070M c4070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4070t_closed)⟩
noncomputable def c4071M : Machine 4 := unpackMachine4 6204644677
noncomputable def c4071tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff13c0c83ffc003c433f10c0f0f0fc000c0c0f003fc033fc
noncomputable def c4071tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00f0c33cfffec00cc0ff33cff80ffefc0f8f0fe0cff83ffe
noncomputable def c4071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c4071tl c4071tr
noncomputable def c4071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c4071t⟩
theorem c4071tl_closed : every (GhostNGram.checkLocal c4071M c4071S 2) c4071tl.values = true := by
  decide +kernel
theorem c4071tr_closed : every (GhostNGram.checkLocal c4071M c4071S 2) c4071tr.values = true := by
  decide +kernel
theorem c4071t_closed : every (GhostNGram.checkLocal c4071M c4071S 2) c4071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c4071tl c4071tr (by decide +kernel) c4071tl_closed c4071tr_closed
noncomputable def c4071 : VerifiedNonhalting4 := ⟨c4071M,
  GhostNGram.check_neverHalts c4071M c4071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4071t_closed)⟩
noncomputable def c4072M : Machine 4 := unpackMachine4 6207844677
noncomputable def c4072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f3f00f1c3c4c3c00c00f0c3c0cfc
noncomputable def c4072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fc3e3fc7ff1f0c8033
noncomputable def c4072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c4072tl c4072tr
noncomputable def c4072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4072t⟩
theorem c4072tl_closed : every (GhostNGram.checkLocal c4072M c4072S 1) c4072tl.values = true := by
  decide +kernel
theorem c4072tr_closed : every (GhostNGram.checkLocal c4072M c4072S 1) c4072tr.values = true := by
  decide +kernel
theorem c4072t_closed : every (GhostNGram.checkLocal c4072M c4072S 1) c4072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c4072tl c4072tr (by decide +kernel) c4072tl_closed c4072tr_closed
noncomputable def c4072 : VerifiedNonhalting4 := ⟨c4072M,
  GhostNGram.check_neverHalts c4072M c4072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4072t_closed)⟩
noncomputable def c4073M : Machine 4 := unpackMachine4 6294244677
noncomputable def c4073tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x560009cca0157bceeae80006f3bcc2000bbcef2c80006f2938200009cedc58055a73baba01560000e0800000032810001b70ca04002800058c00000000600000676e180000b9db963000024e9382
noncomputable def c4073tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x158000247e5690000b2700019de520c0001d274830001949d20c00067798172b24000120c1096f3bcda95a5bcef36a569273bcda2b249cef368109273bcda2b25bcef36ad2b0000483
noncomputable def c4073tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2570806402266) c4073tll c4073tlr
noncomputable def c4073trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x64ac002659e12b000996701589cee55e12b6779dcbb4ad9de772c0566f3b95700219de772ed2b0139dcb01599de772d92b0139dcb000b9dd58bc0028139db384ac04e772d92b6779dcb
noncomputable def c4073trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4259de6dbe5696779b6f95a404e6dbcac90139b6f042404e6dbcac96779b6f84adbcee59c0086f3b96764adbcee59e12b273b96700209cee59d92b273b967b4ac9cee59ed2b6f3b967
noncomputable def c4073tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3103919216999) c4073trl c4073trr
noncomputable def c4073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671118895) c4073tl c4073tr
noncomputable def c4073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1bced39de77902739dbb794a4e90013949ce938000), (unpackWindows 10 3 5 0x2d2b425664ad2b481091592002002b00028000), c4073t⟩
theorem c4073tll_closed : every (GhostNGram.checkLocal c4073M c4073S 2) c4073tll.values = true := by
  decide +kernel
theorem c4073tlr_closed : every (GhostNGram.checkLocal c4073M c4073S 2) c4073tlr.values = true := by
  decide +kernel
theorem c4073tl_closed : every (GhostNGram.checkLocal c4073M c4073S 2) c4073tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2570806402266) c4073tll c4073tlr (by decide +kernel) c4073tll_closed c4073tlr_closed
theorem c4073trl_closed : every (GhostNGram.checkLocal c4073M c4073S 2) c4073trl.values = true := by
  decide +kernel
theorem c4073trr_closed : every (GhostNGram.checkLocal c4073M c4073S 2) c4073trr.values = true := by
  decide +kernel
theorem c4073tr_closed : every (GhostNGram.checkLocal c4073M c4073S 2) c4073tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3103919216999) c4073trl c4073trr (by decide +kernel) c4073trl_closed c4073trr_closed
theorem c4073t_closed : every (GhostNGram.checkLocal c4073M c4073S 2) c4073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671118895) c4073tl c4073tr (by decide +kernel) c4073tl_closed c4073tr_closed
noncomputable def c4073 : VerifiedNonhalting4 := ⟨c4073M,
  GhostNGram.check_neverHalts c4073M c4073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4073t_closed)⟩
noncomputable def c4074M : Machine 4 := unpackMachine4 6310244677
noncomputable def c4074tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fefc3f8c0f23c0cbf032f03c8f3fcfcff3f03c000c0303c0cff000f1
noncomputable def c4074tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cf3003fc00f0c33c33f33cfcffffe0fff8fffec00cff3f3
noncomputable def c4074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c4074tl c4074tr
noncomputable def c4074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c4074t⟩
theorem c4074tl_closed : every (GhostNGram.checkLocal c4074M c4074S 2) c4074tl.values = true := by
  decide +kernel
theorem c4074tr_closed : every (GhostNGram.checkLocal c4074M c4074S 2) c4074tr.values = true := by
  decide +kernel
theorem c4074t_closed : every (GhostNGram.checkLocal c4074M c4074S 2) c4074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c4074tl c4074tr (by decide +kernel) c4074tl_closed c4074tr_closed
noncomputable def c4074 : VerifiedNonhalting4 := ⟨c4074M,
  GhostNGram.check_neverHalts c4074M c4074S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4074t_closed)⟩
noncomputable def c4075M : Machine 4 := unpackMachine4 6326244677
noncomputable def c4075tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c800f103fc433fc000c00ff00c0f03ffc
noncomputable def c4075tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33c33f33003cfffe3c3f8f3fe03ffb0033
noncomputable def c4075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c4075tl c4075tr
noncomputable def c4075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c4075t⟩
theorem c4075tl_closed : every (GhostNGram.checkLocal c4075M c4075S 2) c4075tl.values = true := by
  decide +kernel
theorem c4075tr_closed : every (GhostNGram.checkLocal c4075M c4075S 2) c4075tr.values = true := by
  decide +kernel
theorem c4075t_closed : every (GhostNGram.checkLocal c4075M c4075S 2) c4075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c4075tl c4075tr (by decide +kernel) c4075tl_closed c4075tr_closed
noncomputable def c4075 : VerifiedNonhalting4 := ⟨c4075M,
  GhostNGram.check_neverHalts c4075M c4075S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4075t_closed)⟩
noncomputable def c4076M : Machine 4 := unpackMachine4 7683044677
noncomputable def c4076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cf3fc8cf2f3cbff2f0c8f3c03c4c3c00c03300cf3f32
noncomputable def c4076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4076t⟩
theorem c4076t_closed : every (GhostNGram.checkLocal c4076M c4076S 1) c4076t.values = true := by
  decide +kernel
noncomputable def c4076 : VerifiedNonhalting4 := ⟨c4076M,
  GhostNGram.check_neverHalts c4076M c4076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4076t_closed)⟩
noncomputable def c4077M : Machine 4 := unpackMachine4 8963060677
noncomputable def c4077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0c8ccf03c403030f030d
noncomputable def c4077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4077t⟩
theorem c4077t_closed : every (GhostNGram.checkLocal c4077M c4077S 1) c4077t.values = true := by
  decide +kernel
noncomputable def c4077 : VerifiedNonhalting4 := ⟨c4077M,
  GhostNGram.check_neverHalts c4077M c4077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4077t_closed)⟩
noncomputable def c4078M : Machine 4 := unpackMachine4 9347068677
noncomputable def c4078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f0cccf0fc80f2f3cbff2f0c80f10c34c3c00c03303cf3f32
noncomputable def c4078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4078t⟩
theorem c4078t_closed : every (GhostNGram.checkLocal c4078M c4078S 1) c4078t.values = true := by
  decide +kernel
noncomputable def c4078 : VerifiedNonhalting4 := ⟨c4078M,
  GhostNGram.check_neverHalts c4078M c4078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4078t_closed)⟩
noncomputable def c4079M : Machine 4 := unpackMachine4 9475068677
noncomputable def c4079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3c3333fff2f3c83f2030ff32f0c833203c403030f0f3c0c340f2
noncomputable def c4079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4079t⟩
theorem c4079t_closed : every (GhostNGram.checkLocal c4079M c4079S 1) c4079t.values = true := by
  decide +kernel
noncomputable def c4079 : VerifiedNonhalting4 := ⟨c4079M,
  GhostNGram.check_neverHalts c4079M c4079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4079t_closed)⟩
noncomputable def c4080M : Machine 4 := unpackMachine4 9539068677
noncomputable def c4080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3c3333c0030fcbff20c0c0f2f0cbf3203c403030f0f3c0c37cf2
noncomputable def c4080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4080t⟩
theorem c4080t_closed : every (GhostNGram.checkLocal c4080M c4080S 1) c4080t.values = true := by
  decide +kernel
noncomputable def c4080 : VerifiedNonhalting4 := ⟨c4080M,
  GhostNGram.check_neverHalts c4080M c4080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4080t_closed)⟩
noncomputable def c4081M : Machine 4 := unpackMachine4 9859068677
noncomputable def c4081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c0f20fcc30d00c0c3c03c7c32
noncomputable def c4081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4081t⟩
theorem c4081t_closed : every (GhostNGram.checkLocal c4081M c4081S 1) c4081t.values = true := by
  decide +kernel
noncomputable def c4081 : VerifiedNonhalting4 := ⟨c4081M,
  GhostNGram.check_neverHalts c4081M c4081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4081t_closed)⟩
noncomputable def c4082M : Machine 4 := unpackMachine4 10115068677
noncomputable def c4082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf03c83f20fcc30d00c0c3c03c7c32
noncomputable def c4082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4082t⟩
theorem c4082t_closed : every (GhostNGram.checkLocal c4082M c4082S 1) c4082t.values = true := by
  decide +kernel
noncomputable def c4082 : VerifiedNonhalting4 := ⟨c4082M,
  GhostNGram.check_neverHalts c4082M c4082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4082t_closed)⟩
noncomputable def c4083M : Machine 4 := unpackMachine4 10179068677
noncomputable def c4083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf03c83f20fcc30d00c0c3c03c7c32
noncomputable def c4083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4083t⟩
theorem c4083t_closed : every (GhostNGram.checkLocal c4083M c4083S 1) c4083t.values = true := by
  decide +kernel
noncomputable def c4083 : VerifiedNonhalting4 := ⟨c4083M,
  GhostNGram.check_neverHalts c4083M c4083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4083t_closed)⟩
noncomputable def c4084M : Machine 4 := unpackMachine4 9027076677
noncomputable def c4084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333fc320f34c32030c33103c403c00c0cf030f030d
noncomputable def c4084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4084t⟩
theorem c4084t_closed : every (GhostNGram.checkLocal c4084M c4084S 1) c4084t.values = true := by
  decide +kernel
noncomputable def c4084 : VerifiedNonhalting4 := ⟨c4084M,
  GhostNGram.check_neverHalts c4084M c4084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4084t_closed)⟩
noncomputable def c4085M : Machine 4 := unpackMachine4 9091076677
noncomputable def c4085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf333c0030337c32030c0f10034c3c00c0c3000c430d
noncomputable def c4085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4085t⟩
theorem c4085t_closed : every (GhostNGram.checkLocal c4085M c4085S 1) c4085t.values = true := by
  decide +kernel
noncomputable def c4085 : VerifiedNonhalting4 := ⟨c4085M,
  GhostNGram.check_neverHalts c4085M c4085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4085t_closed)⟩
noncomputable def c4086M : Machine 4 := unpackMachine4 9347076677
noncomputable def c4086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf030fcf2ffc83c3f0c80f10c34c3c00c03303cf3f32
noncomputable def c4086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4086t⟩
theorem c4086t_closed : every (GhostNGram.checkLocal c4086M c4086S 1) c4086t.values = true := by
  decide +kernel
noncomputable def c4086 : VerifiedNonhalting4 := ⟨c4086M,
  GhostNGram.check_neverHalts c4086M c4086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4086t_closed)⟩
noncomputable def c4087M : Machine 4 := unpackMachine4 9475076677
noncomputable def c4087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf030fcf2ffc83c30cc830df0c8f3c00c0c3c03c7f32
noncomputable def c4087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4087t⟩
theorem c4087t_closed : every (GhostNGram.checkLocal c4087M c4087S 1) c4087t.values = true := by
  decide +kernel
noncomputable def c4087 : VerifiedNonhalting4 := ⟨c4087M,
  GhostNGram.check_neverHalts c4087M c4087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4087t_closed)⟩
noncomputable def c4088M : Machine 4 := unpackMachine4 9667076677
noncomputable def c4088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccff0c80f303c403030f030d
noncomputable def c4088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4088t⟩
theorem c4088t_closed : every (GhostNGram.checkLocal c4088M c4088S 1) c4088t.values = true := by
  decide +kernel
noncomputable def c4088 : VerifiedNonhalting4 := ⟨c4088M,
  GhostNGram.check_neverHalts c4088M c4088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4088t_closed)⟩
noncomputable def c4089M : Machine 4 := unpackMachine4 9731076677
noncomputable def c4089t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf03cf00ff0cb30d333703330340f1c3c4c3c00c3c3030c430d
noncomputable def c4089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4089t⟩
theorem c4089t_closed : every (GhostNGram.checkLocal c4089M c4089S 1) c4089t.values = true := by
  decide +kernel
noncomputable def c4089 : VerifiedNonhalting4 := ⟨c4089M,
  GhostNGram.check_neverHalts c4089M c4089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4089t_closed)⟩
noncomputable def c4090M : Machine 4 := unpackMachine4 10115076677
noncomputable def c4090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc80f30fcc30d00c0c3c03c7c32
noncomputable def c4090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4090t⟩
theorem c4090t_closed : every (GhostNGram.checkLocal c4090M c4090S 1) c4090t.values = true := by
  decide +kernel
noncomputable def c4090 : VerifiedNonhalting4 := ⟨c4090M,
  GhostNGram.check_neverHalts c4090M c4090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4090t_closed)⟩
noncomputable def c4091M : Machine 4 := unpackMachine4 8963092677
noncomputable def c4091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ff32f3cbff203c430d00c0c3c3cf3c32
noncomputable def c4091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4091t⟩
theorem c4091t_closed : every (GhostNGram.checkLocal c4091M c4091S 1) c4091t.values = true := by
  decide +kernel
noncomputable def c4091 : VerifiedNonhalting4 := ⟨c4091M,
  GhostNGram.check_neverHalts c4091M c4091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4091t_closed)⟩
noncomputable def c4092M : Machine 4 := unpackMachine4 9027108677
noncomputable def c4092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3230c830d0cc40f10f34c3c0cf0ff000c0cf000f0f3c
noncomputable def c4092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf030c0cf333fcf23fcbf320cc8f3233cbff2
noncomputable def c4092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4092tl c4092tr
noncomputable def c4092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4092t⟩
theorem c4092tl_closed : every (GhostNGram.checkLocal c4092M c4092S 1) c4092tl.values = true := by
  decide +kernel
theorem c4092tr_closed : every (GhostNGram.checkLocal c4092M c4092S 1) c4092tr.values = true := by
  decide +kernel
theorem c4092t_closed : every (GhostNGram.checkLocal c4092M c4092S 1) c4092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4092tl c4092tr (by decide +kernel) c4092tl_closed c4092tr_closed
noncomputable def c4092 : VerifiedNonhalting4 := ⟨c4092M,
  GhostNGram.check_neverHalts c4092M c4092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4092t_closed)⟩
noncomputable def c4093M : Machine 4 := unpackMachine4 9091108677
noncomputable def c4093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80c300c800d0c34f3c00c0c3c03c7c32
noncomputable def c4093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4093t⟩
theorem c4093t_closed : every (GhostNGram.checkLocal c4093M c4093S 1) c4093t.values = true := by
  decide +kernel
noncomputable def c4093 : VerifiedNonhalting4 := ⟨c4093M,
  GhostNGram.check_neverHalts c4093M c4093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4093t_closed)⟩
noncomputable def c4094M : Machine 4 := unpackMachine4 9219108677
noncomputable def c4094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80f10c340cd30f0f3c00c0c303cc0031
noncomputable def c4094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf003c30f333fff20ccbf32f3c80c3
noncomputable def c4094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4094tl c4094tr
noncomputable def c4094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4094t⟩
theorem c4094tl_closed : every (GhostNGram.checkLocal c4094M c4094S 1) c4094tl.values = true := by
  decide +kernel
theorem c4094tr_closed : every (GhostNGram.checkLocal c4094M c4094S 1) c4094tr.values = true := by
  decide +kernel
theorem c4094t_closed : every (GhostNGram.checkLocal c4094M c4094S 1) c4094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4094tl c4094tr (by decide +kernel) c4094tl_closed c4094tr_closed
noncomputable def c4094 : VerifiedNonhalting4 := ⟨c4094M,
  GhostNGram.check_neverHalts c4094M c4094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4094t_closed)⟩
noncomputable def c4095M : Machine 4 := unpackMachine4 9347108677
noncomputable def c4095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80c300c80f10c34c3c00c03303cf3c32
noncomputable def c4095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4095t⟩
theorem c4095t_closed : every (GhostNGram.checkLocal c4095M c4095S 1) c4095t.values = true := by
  decide +kernel
noncomputable def c4095 : VerifiedNonhalting4 := ⟨c4095M,
  GhostNGram.check_neverHalts c4095M c4095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4095t_closed)⟩
noncomputable def c4096M : Machine 4 := unpackMachine4 9411108677
noncomputable def c4096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0cc40f10c34c3c00c0cf03fc0f3c
noncomputable def c4096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c0c3333fcf2f0c8332fccbff2
noncomputable def c4096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4096tl c4096tr
noncomputable def c4096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4096t⟩
theorem c4096tl_closed : every (GhostNGram.checkLocal c4096M c4096S 1) c4096tl.values = true := by
  decide +kernel
theorem c4096tr_closed : every (GhostNGram.checkLocal c4096M c4096S 1) c4096tr.values = true := by
  decide +kernel
theorem c4096t_closed : every (GhostNGram.checkLocal c4096M c4096S 1) c4096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4096tl c4096tr (by decide +kernel) c4096tl_closed c4096tr_closed
noncomputable def c4096 : VerifiedNonhalting4 := ⟨c4096M,
  GhostNGram.check_neverHalts c4096M c4096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4096t_closed)⟩
noncomputable def c4097M : Machine 4 := unpackMachine4 9475108677
noncomputable def c4097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbf32f3c80c3f0c830d00c8f3c00c0c3c03c4332
noncomputable def c4097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4097t⟩
theorem c4097t_closed : every (GhostNGram.checkLocal c4097M c4097S 1) c4097t.values = true := by
  decide +kernel
noncomputable def c4097 : VerifiedNonhalting4 := ⟨c4097M,
  GhostNGram.check_neverHalts c4097M c4097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4097t_closed)⟩
noncomputable def c4098M : Machine 4 := unpackMachine4 9539108677
noncomputable def c4098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf030cccf000fcf2ffc8303f0c830d00c8f3c00c0c3c03c7f32
noncomputable def c4098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4098t⟩
theorem c4098t_closed : every (GhostNGram.checkLocal c4098M c4098S 1) c4098t.values = true := by
  decide +kernel
noncomputable def c4098 : VerifiedNonhalting4 := ⟨c4098M,
  GhostNGram.check_neverHalts c4098M c4098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4098t_closed)⟩
noncomputable def c4099M : Machine 4 := unpackMachine4 9667108677
noncomputable def c4099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff2fccbcf203cc30d00c8f3c00c0c3c03c7c32
noncomputable def c4099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4099t⟩
theorem c4099t_closed : every (GhostNGram.checkLocal c4099M c4099S 1) c4099t.values = true := by
  decide +kernel
noncomputable def c4099 : VerifiedNonhalting4 := ⟨c4099M,
  GhostNGram.check_neverHalts c4099M c4099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4099t_closed)⟩
noncomputable def c4100M : Machine 4 := unpackMachine4 9859108677
noncomputable def c4100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf0f333c0f3f3cbff2303fc320c3403203c403030f0f3c0037f32
noncomputable def c4100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4100t⟩
theorem c4100t_closed : every (GhostNGram.checkLocal c4100M c4100S 1) c4100t.values = true := by
  decide +kernel
noncomputable def c4100 : VerifiedNonhalting4 := ⟨c4100M,
  GhostNGram.check_neverHalts c4100M c4100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4100t_closed)⟩
noncomputable def c4101M : Machine 4 := unpackMachine4 10115108677
noncomputable def c4101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccfffcbcf20fc80f3f0c830d00c8f3c00c0c3c03c7f32
noncomputable def c4101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4101t⟩
theorem c4101t_closed : every (GhostNGram.checkLocal c4101M c4101S 1) c4101t.values = true := by
  decide +kernel
noncomputable def c4101 : VerifiedNonhalting4 := ⟨c4101M,
  GhostNGram.check_neverHalts c4101M c4101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4101t_closed)⟩
noncomputable def c4102M : Machine 4 := unpackMachine4 10179108677
noncomputable def c4102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf03cfcf2ffc83f3f0c830d00c8f3c00c0c3c03c7f32
noncomputable def c4102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4102t⟩
theorem c4102t_closed : every (GhostNGram.checkLocal c4102M c4102S 1) c4102t.values = true := by
  decide +kernel
noncomputable def c4102 : VerifiedNonhalting4 := ⟨c4102M,
  GhostNGram.check_neverHalts c4102M c4102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4102t_closed)⟩
noncomputable def c4103M : Machine 4 := unpackMachine4 9027116677
noncomputable def c4103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff2fccbcf2000c0f10c34c3c00c03303cf3c32
noncomputable def c4103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4103t⟩
theorem c4103t_closed : every (GhostNGram.checkLocal c4103M c4103S 1) c4103t.values = true := by
  decide +kernel
noncomputable def c4103 : VerifiedNonhalting4 := ⟨c4103M,
  GhostNGram.check_neverHalts c4103M c4103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4103t_closed)⟩
noncomputable def c4104M : Machine 4 := unpackMachine4 9347116677
noncomputable def c4104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcff3cbff2000c30df0c8f3c00c0c3c03c7f32
noncomputable def c4104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4104t⟩
theorem c4104t_closed : every (GhostNGram.checkLocal c4104M c4104S 1) c4104t.values = true := by
  decide +kernel
noncomputable def c4104 : VerifiedNonhalting4 := ⟨c4104M,
  GhostNGram.check_neverHalts c4104M c4104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4104t_closed)⟩
noncomputable def c4105M : Machine 4 := unpackMachine4 9475116677
noncomputable def c4105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf030cccfffcbf32f3c8003f0c830d00c8f3c00c0c3c03c4332
noncomputable def c4105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4105t⟩
theorem c4105t_closed : every (GhostNGram.checkLocal c4105M c4105S 1) c4105t.values = true := by
  decide +kernel
noncomputable def c4105 : VerifiedNonhalting4 := ⟨c4105M,
  GhostNGram.check_neverHalts c4105M c4105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4105t_closed)⟩
noncomputable def c4106M : Machine 4 := unpackMachine4 9731116677
noncomputable def c4106tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0f03c3c3cfc0fff00c0f03f303c3c03c30000c030300ccc0fcf0
noncomputable def c4106tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc343f0d0c3c43cf100c3433310fcc400313ccf0ff3c030c400f1
noncomputable def c4106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64572) c4106tll c4106tlr
noncomputable def c4106trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffccbf0f23cccbf3323fccbf0323f0c83fcd0333433cd3c0cbfc32
noncomputable def c4106trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf3c33c3ccf3f33c0c0f03c3c0c33fcfcbfff200ccc30cf
noncomputable def c4106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c4106trl c4106trr
noncomputable def c4106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c4106tl c4106tr
noncomputable def c4106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c4106t⟩
theorem c4106tll_closed : every (GhostNGram.checkLocal c4106M c4106S 2) c4106tll.values = true := by
  decide +kernel
theorem c4106tlr_closed : every (GhostNGram.checkLocal c4106M c4106S 2) c4106tlr.values = true := by
  decide +kernel
theorem c4106tl_closed : every (GhostNGram.checkLocal c4106M c4106S 2) c4106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64572) c4106tll c4106tlr (by decide +kernel) c4106tll_closed c4106tlr_closed
theorem c4106trl_closed : every (GhostNGram.checkLocal c4106M c4106S 2) c4106trl.values = true := by
  decide +kernel
theorem c4106trr_closed : every (GhostNGram.checkLocal c4106M c4106S 2) c4106trr.values = true := by
  decide +kernel
theorem c4106tr_closed : every (GhostNGram.checkLocal c4106M c4106S 2) c4106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c4106trl c4106trr (by decide +kernel) c4106trl_closed c4106trr_closed
theorem c4106t_closed : every (GhostNGram.checkLocal c4106M c4106S 2) c4106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c4106tl c4106tr (by decide +kernel) c4106tl_closed c4106tr_closed
noncomputable def c4106 : VerifiedNonhalting4 := ⟨c4106M,
  GhostNGram.check_neverHalts c4106M c4106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4106t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c4107M : Machine 4 := unpackMachine4 10051116677
noncomputable def c4107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcff3cbff200cc30df0c8f3c00c0c3c03c7f32
noncomputable def c4107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4107t⟩
theorem c4107t_closed : every (GhostNGram.checkLocal c4107M c4107S 1) c4107t.values = true := by
  decide +kernel
noncomputable def c4107 : VerifiedNonhalting4 := ⟨c4107M,
  GhostNGram.check_neverHalts c4107M c4107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4107t_closed)⟩
noncomputable def c4108M : Machine 4 := unpackMachine4 10115116677
noncomputable def c4108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccfffcbcf20fc8033fcc830df0c8f3c00c0c3c03c40f2
noncomputable def c4108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4108t⟩
theorem c4108t_closed : every (GhostNGram.checkLocal c4108M c4108S 1) c4108t.values = true := by
  decide +kernel
noncomputable def c4108 : VerifiedNonhalting4 := ⟨c4108M,
  GhostNGram.check_neverHalts c4108M c4108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4108t_closed)⟩
noncomputable def c4109M : Machine 4 := unpackMachine4 8963140677
noncomputable def c4109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3cf7f3df0c8cf1f3c7c3c00c0c3c03c433d
noncomputable def c4109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4109t⟩
theorem c4109t_closed : every (GhostNGram.checkLocal c4109M c4109S 1) c4109t.values = true := by
  decide +kernel
noncomputable def c4109 : VerifiedNonhalting4 := ⟨c4109M,
  GhostNGram.check_neverHalts c4109M c4109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4109t_closed)⟩
noncomputable def c4110M : Machine 4 := unpackMachine4 9007948677
noncomputable def c4110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdf0c8c3d0cf4f3d30f033100c0cf03fc00f1
noncomputable def c4110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf33f8ffef3c8ff2ffcbc0f
noncomputable def c4110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4110tl c4110tr
noncomputable def c4110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4110t⟩
theorem c4110tl_closed : every (GhostNGram.checkLocal c4110M c4110S 1) c4110tl.values = true := by
  decide +kernel
theorem c4110tr_closed : every (GhostNGram.checkLocal c4110M c4110S 1) c4110tr.values = true := by
  decide +kernel
theorem c4110t_closed : every (GhostNGram.checkLocal c4110M c4110S 1) c4110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4110tl c4110tr (by decide +kernel) c4110tl_closed c4110tr_closed
noncomputable def c4110 : VerifiedNonhalting4 := ⟨c4110M,
  GhostNGram.check_neverHalts c4110M c4110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4110t_closed)⟩
noncomputable def c4111M : Machine 4 := unpackMachine4 9027156677
noncomputable def c4111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33dccf40f13cc7f31c3c4c3c0cc7cf000c0cf0c0f3331
noncomputable def c4111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0cf330fcc3c33fffd30cb3fdfcf43fd3ff7c32
noncomputable def c4111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c4111tl c4111tr
noncomputable def c4111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4111t⟩
theorem c4111tl_closed : every (GhostNGram.checkLocal c4111M c4111S 1) c4111tl.values = true := by
  decide +kernel
theorem c4111tr_closed : every (GhostNGram.checkLocal c4111M c4111S 1) c4111tr.values = true := by
  decide +kernel
theorem c4111t_closed : every (GhostNGram.checkLocal c4111M c4111S 1) c4111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c4111tl c4111tr (by decide +kernel) c4111tl_closed c4111tr_closed
noncomputable def c4111 : VerifiedNonhalting4 := ⟨c4111M,
  GhostNGram.check_neverHalts c4111M c4111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4111t_closed)⟩
noncomputable def c4112M : Machine 4 := unpackMachine4 9091156677
noncomputable def c4112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f70f100f703100c0c3030f00f1
noncomputable def c4112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ccc3303fc32ccf40fdc3f4c03
noncomputable def c4112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c4112tl c4112tr
noncomputable def c4112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4112t⟩
theorem c4112tl_closed : every (GhostNGram.checkLocal c4112M c4112S 1) c4112tl.values = true := by
  decide +kernel
theorem c4112tr_closed : every (GhostNGram.checkLocal c4112M c4112S 1) c4112tr.values = true := by
  decide +kernel
theorem c4112t_closed : every (GhostNGram.checkLocal c4112M c4112S 1) c4112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c4112tl c4112tr (by decide +kernel) c4112tl_closed c4112tr_closed
noncomputable def c4112 : VerifiedNonhalting4 := ⟨c4112M,
  GhostNGram.check_neverHalts c4112M c4112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4112t_closed)⟩
noncomputable def c4113M : Machine 4 := unpackMachine4 9667156677
noncomputable def c4113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff0c8cf3f3cc33d3cf7c3c00c0c3c03c7f3d
noncomputable def c4113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4113t⟩
theorem c4113t_closed : every (GhostNGram.checkLocal c4113M c4113S 1) c4113t.values = true := by
  decide +kernel
noncomputable def c4113 : VerifiedNonhalting4 := ⟨c4113M,
  GhostNGram.check_neverHalts c4113M c4113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4113t_closed)⟩
noncomputable def c4114M : Machine 4 := unpackMachine4 9731156677
noncomputable def c4114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d30f7c3d0cf7c3100c3c3030f00f1
noncomputable def c4114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff3cfc0f333fc3333f7cfdf0c8cf3
noncomputable def c4114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c4114tl c4114tr
noncomputable def c4114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4114t⟩
theorem c4114tl_closed : every (GhostNGram.checkLocal c4114M c4114S 1) c4114tl.values = true := by
  decide +kernel
theorem c4114tr_closed : every (GhostNGram.checkLocal c4114M c4114S 1) c4114tr.values = true := by
  decide +kernel
theorem c4114t_closed : every (GhostNGram.checkLocal c4114M c4114S 1) c4114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c4114tl c4114tr (by decide +kernel) c4114tl_closed c4114tr_closed
noncomputable def c4114 : VerifiedNonhalting4 := ⟨c4114M,
  GhostNGram.check_neverHalts c4114M c4114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4114t_closed)⟩
noncomputable def c4115M : Machine 4 := unpackMachine4 8963180677
noncomputable def c4115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ff32f3cbff203c433d00c0c3c3cf3c32
noncomputable def c4115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4115t⟩
theorem c4115t_closed : every (GhostNGram.checkLocal c4115M c4115S 1) c4115t.values = true := by
  decide +kernel
noncomputable def c4115 : VerifiedNonhalting4 := ⟨c4115M,
  GhostNGram.check_neverHalts c4115M c4115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4115t_closed)⟩
noncomputable def c4116M : Machine 4 := unpackMachine4 9091188677
noncomputable def c4116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3c3333c3f203cbcf2ffcbc3203f43fd03c403030f0f3c0cf7f32
noncomputable def c4116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4116t⟩
theorem c4116t_closed : every (GhostNGram.checkLocal c4116M c4116S 1) c4116t.values = true := by
  decide +kernel
noncomputable def c4116 : VerifiedNonhalting4 := ⟨c4116M,
  GhostNGram.check_neverHalts c4116M c4116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4116t_closed)⟩
noncomputable def c4117M : Machine 4 := unpackMachine4 9219188677
noncomputable def c4117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80f10cf43fd30f0f3c00c0cf03fc0331
noncomputable def c4117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3fff203cbcf20fc83c3
noncomputable def c4117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c4117tl c4117tr
noncomputable def c4117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4117t⟩
theorem c4117tl_closed : every (GhostNGram.checkLocal c4117M c4117S 1) c4117tl.values = true := by
  decide +kernel
theorem c4117tr_closed : every (GhostNGram.checkLocal c4117M c4117S 1) c4117tr.values = true := by
  decide +kernel
theorem c4117t_closed : every (GhostNGram.checkLocal c4117M c4117S 1) c4117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c4117tl c4117tr (by decide +kernel) c4117tl_closed c4117tr_closed
noncomputable def c4117 : VerifiedNonhalting4 := ⟨c4117M,
  GhostNGram.check_neverHalts c4117M c4117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4117t_closed)⟩
noncomputable def c4118M : Machine 4 := unpackMachine4 9347188677
noncomputable def c4118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffc80f2f3c83c3f0c80f10cf4c3c00c03303cf3f32
noncomputable def c4118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4118t⟩
theorem c4118t_closed : every (GhostNGram.checkLocal c4118M c4118S 1) c4118t.values = true := by
  decide +kernel
noncomputable def c4118 : VerifiedNonhalting4 := ⟨c4118M,
  GhostNGram.check_neverHalts c4118M c4118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4118t_closed)⟩
noncomputable def c4119M : Machine 4 := unpackMachine4 9411188677
noncomputable def c4119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0cc40f10cf4c3c00c0cf03fc0f3c
noncomputable def c4119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3c3333c3f2fcc80f2f3cbff2
noncomputable def c4119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4119tl c4119tr
noncomputable def c4119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4119t⟩
theorem c4119tl_closed : every (GhostNGram.checkLocal c4119M c4119S 1) c4119tl.values = true := by
  decide +kernel
theorem c4119tr_closed : every (GhostNGram.checkLocal c4119M c4119S 1) c4119tr.values = true := by
  decide +kernel
theorem c4119t_closed : every (GhostNGram.checkLocal c4119M c4119S 1) c4119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4119tl c4119tr (by decide +kernel) c4119tl_closed c4119tr_closed
noncomputable def c4119 : VerifiedNonhalting4 := ⟨c4119M,
  GhostNGram.check_neverHalts c4119M c4119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4119t_closed)⟩
noncomputable def c4120M : Machine 4 := unpackMachine4 9475188677
noncomputable def c4120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f0cccfffc80f2f3c80c30cc833df0c8f3c00c0c3c03c7f32
noncomputable def c4120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4120t⟩
theorem c4120t_closed : every (GhostNGram.checkLocal c4120M c4120S 1) c4120t.values = true := by
  decide +kernel
noncomputable def c4120 : VerifiedNonhalting4 := ⟨c4120M,
  GhostNGram.check_neverHalts c4120M c4120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4120t_closed)⟩
noncomputable def c4121M : Machine 4 := unpackMachine4 9539188677
noncomputable def c4121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f0cccf000fcf2ffc8303fcc833df0c8f3c00c0c3c03c40f2
noncomputable def c4121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4121t⟩
theorem c4121t_closed : every (GhostNGram.checkLocal c4121M c4121S 1) c4121t.values = true := by
  decide +kernel
noncomputable def c4121 : VerifiedNonhalting4 := ⟨c4121M,
  GhostNGram.check_neverHalts c4121M c4121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4121t_closed)⟩
noncomputable def c4122M : Machine 4 := unpackMachine4 9859188677
noncomputable def c4122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff203cbcf20fcc33df0c8f3c00c0c3c03c7f32
noncomputable def c4122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4122t⟩
theorem c4122t_closed : every (GhostNGram.checkLocal c4122M c4122S 1) c4122t.values = true := by
  decide +kernel
noncomputable def c4122 : VerifiedNonhalting4 := ⟨c4122M,
  GhostNGram.check_neverHalts c4122M c4122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4122t_closed)⟩
noncomputable def c4123M : Machine 4 := unpackMachine4 10115188677
noncomputable def c4123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcfffcbcf20fc83f3fcc833df0c8f3c00c0c3c03c40f2
noncomputable def c4123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4123t⟩
theorem c4123t_closed : every (GhostNGram.checkLocal c4123M c4123S 1) c4123t.values = true := by
  decide +kernel
noncomputable def c4123 : VerifiedNonhalting4 := ⟨c4123M,
  GhostNGram.check_neverHalts c4123M c4123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4123t_closed)⟩
noncomputable def c4124M : Machine 4 := unpackMachine4 10179188677
noncomputable def c4124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff203cbcf20fcc33df0c8f3c00c0c3c03c7f32
noncomputable def c4124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4124t⟩
theorem c4124t_closed : every (GhostNGram.checkLocal c4124M c4124S 1) c4124t.values = true := by
  decide +kernel
noncomputable def c4124 : VerifiedNonhalting4 := ⟨c4124M,
  GhostNGram.check_neverHalts c4124M c4124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4124t_closed)⟩
noncomputable def c4125M : Machine 4 := unpackMachine4 9347196677
noncomputable def c4125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff2fccbcf2030c0f10cf4c3c00c03303cf3c32
noncomputable def c4125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4125t⟩
theorem c4125t_closed : every (GhostNGram.checkLocal c4125M c4125S 1) c4125t.values = true := by
  decide +kernel
noncomputable def c4125 : VerifiedNonhalting4 := ⟨c4125M,
  GhostNGram.check_neverHalts c4125M c4125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4125t_closed)⟩
noncomputable def c4126M : Machine 4 := unpackMachine4 9475196677
noncomputable def c4126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fff2fccbcf2030c33df0c8f3c00c0c3c03c4332
noncomputable def c4126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4126t⟩
theorem c4126t_closed : every (GhostNGram.checkLocal c4126M c4126S 1) c4126t.values = true := by
  decide +kernel
noncomputable def c4126 : VerifiedNonhalting4 := ⟨c4126M,
  GhostNGram.check_neverHalts c4126M c4126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4126t_closed)⟩
noncomputable def c4127M : Machine 4 := unpackMachine4 9667196677
noncomputable def c4127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcff3cbff203cc33df0c8f3c00c0c3c03c7f32
noncomputable def c4127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4127t⟩
theorem c4127t_closed : every (GhostNGram.checkLocal c4127M c4127S 1) c4127t.values = true := by
  decide +kernel
noncomputable def c4127 : VerifiedNonhalting4 := ⟨c4127M,
  GhostNGram.check_neverHalts c4127M c4127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4127t_closed)⟩
noncomputable def c4128M : Machine 4 := unpackMachine4 10115196677
noncomputable def c4128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf03cc3f2ffc83f3fcc833df0c8f3c00c0c3c03c7cf2
noncomputable def c4128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4128t⟩
theorem c4128t_closed : every (GhostNGram.checkLocal c4128M c4128S 1) c4128t.values = true := by
  decide +kernel
noncomputable def c4128 : VerifiedNonhalting4 := ⟨c4128M,
  GhostNGram.check_neverHalts c4128M c4128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4128t_closed)⟩
noncomputable def c4129M : Machine 4 := unpackMachine4 10246244677
noncomputable def c4129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4cfcf3f00f1c3c0c3c00c303003c3c3c
noncomputable def c4129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cf0efc38ccff0cbc0e0fc4ff1ffc430e
noncomputable def c4129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c4129tl c4129tr
noncomputable def c4129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4129t⟩
theorem c4129tl_closed : every (GhostNGram.checkLocal c4129M c4129S 1) c4129tl.values = true := by
  decide +kernel
theorem c4129tr_closed : every (GhostNGram.checkLocal c4129M c4129S 1) c4129tr.values = true := by
  decide +kernel
theorem c4129t_closed : every (GhostNGram.checkLocal c4129M c4129S 1) c4129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c4129tl c4129tr (by decide +kernel) c4129tl_closed c4129tr_closed
noncomputable def c4129 : VerifiedNonhalting4 := ⟨c4129M,
  GhostNGram.check_neverHalts c4129M c4129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4129t_closed)⟩
noncomputable def c4130M : Machine 4 := unpackMachine4 10249444677
noncomputable def c4130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc38ccf03c403030f3c32
noncomputable def c4130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4130t⟩
theorem c4130t_closed : every (GhostNGram.checkLocal c4130M c4130S 1) c4130t.values = true := by
  decide +kernel
noncomputable def c4130 : VerifiedNonhalting4 := ⟨c4130M,
  GhostNGram.check_neverHalts c4130M c4130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4130t_closed)⟩
noncomputable def c4131M : Machine 4 := unpackMachine4 10636644677
noncomputable def c4131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f0cccfffcbcf20fc830efcc80f1f0c8c3c00c03303cf00f2
noncomputable def c4131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4131t⟩
theorem c4131t_closed : every (GhostNGram.checkLocal c4131M c4131S 1) c4131t.values = true := by
  decide +kernel
noncomputable def c4131 : VerifiedNonhalting4 := ⟨c4131M,
  GhostNGram.check_neverHalts c4131M c4131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4131t_closed)⟩
noncomputable def c4132M : Machine 4 := unpackMachine4 10639844677
noncomputable def c4132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf030fff20c383c3fcc80f1f0c8c3c00c03303cf3cf2
noncomputable def c4132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4132t⟩
theorem c4132t_closed : every (GhostNGram.checkLocal c4132M c4132S 1) c4132t.values = true := by
  decide +kernel
noncomputable def c4132 : VerifiedNonhalting4 := ⟨c4132M,
  GhostNGram.check_neverHalts c4132M c4132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4132t_closed)⟩
noncomputable def c4133M : Machine 4 := unpackMachine4 10959844677
noncomputable def c4133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0c380f303c403030f3c32
noncomputable def c4133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4133t⟩
theorem c4133t_closed : every (GhostNGram.checkLocal c4133M c4133S 1) c4133t.values = true := by
  decide +kernel
noncomputable def c4133 : VerifiedNonhalting4 := ⟨c4133M,
  GhostNGram.check_neverHalts c4133M c4133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4133t_closed)⟩
noncomputable def c4134M : Machine 4 := unpackMachine4 11279844677
noncomputable def c4134t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf003c30cf00c38f0ce003cc00f103fc4303c000c003f00cff0f032
noncomputable def c4134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c4134t⟩
theorem c4134t_closed : every (GhostNGram.checkLocal c4134M c4134S 2) c4134t.values = true := by
  decide +kernel
noncomputable def c4134 : VerifiedNonhalting4 := ⟨c4134M,
  GhostNGram.check_neverHalts c4134M c4134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4134t_closed)⟩
noncomputable def c4135M : Machine 4 := unpackMachine4 11343844677
noncomputable def c4135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc4cf1f3c43f133f3cfc00c0c3cf0f00f1
noncomputable def c4135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0f3c3ccccf3c3bf0ef0cbc0e0c3b033
noncomputable def c4135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4135tl c4135tr
noncomputable def c4135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4135t⟩
theorem c4135tl_closed : every (GhostNGram.checkLocal c4135M c4135S 1) c4135tl.values = true := by
  decide +kernel
theorem c4135tr_closed : every (GhostNGram.checkLocal c4135M c4135S 1) c4135tr.values = true := by
  decide +kernel
theorem c4135t_closed : every (GhostNGram.checkLocal c4135M c4135S 1) c4135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4135tl c4135tr (by decide +kernel) c4135tl_closed c4135tr_closed
noncomputable def c4135 : VerifiedNonhalting4 := ⟨c4135M,
  GhostNGram.check_neverHalts c4135M c4135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4135t_closed)⟩
noncomputable def c4136M : Machine 4 := unpackMachine4 10262244677
noncomputable def c4136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fcf2ffc830e03c7c3200c0c3c3cf3f32
noncomputable def c4136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4136t⟩
theorem c4136t_closed : every (GhostNGram.checkLocal c4136M c4136S 1) c4136t.values = true := by
  decide +kernel
noncomputable def c4136 : VerifiedNonhalting4 := ⟨c4136M,
  GhostNGram.check_neverHalts c4136M c4136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4136t_closed)⟩
noncomputable def c4137M : Machine 4 := unpackMachine4 10265460677
noncomputable def c4137tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0ff030f0f3c3cc3f3000c0c30f0c0cf0
noncomputable def c4137tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x370f10fc73f10cc733100c703130c40f1
noncomputable def c4137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c4137tll c4137tlr
noncomputable def c4137trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8ccd0f373cd3c340cd303430dcc370cd
noncomputable def c4137trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fcceff38ccf0c3b30ef3cbff2f03bf0e
noncomputable def c4137tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c4137trl c4137trr
noncomputable def c4137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c4137tl c4137tr
noncomputable def c4137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c4137t⟩
theorem c4137tll_closed : every (GhostNGram.checkLocal c4137M c4137S 1) c4137tll.values = true := by
  decide +kernel
theorem c4137tlr_closed : every (GhostNGram.checkLocal c4137M c4137S 1) c4137tlr.values = true := by
  decide +kernel
theorem c4137tl_closed : every (GhostNGram.checkLocal c4137M c4137S 1) c4137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c4137tll c4137tlr (by decide +kernel) c4137tll_closed c4137tlr_closed
theorem c4137trl_closed : every (GhostNGram.checkLocal c4137M c4137S 1) c4137trl.values = true := by
  decide +kernel
theorem c4137trr_closed : every (GhostNGram.checkLocal c4137M c4137S 1) c4137trr.values = true := by
  decide +kernel
theorem c4137tr_closed : every (GhostNGram.checkLocal c4137M c4137S 1) c4137tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c4137trl c4137trr (by decide +kernel) c4137trl_closed c4137trr_closed
theorem c4137t_closed : every (GhostNGram.checkLocal c4137M c4137S 1) c4137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c4137tl c4137tr (by decide +kernel) c4137tl_closed c4137tr_closed
noncomputable def c4137 : VerifiedNonhalting4 := ⟨c4137M,
  GhostNGram.check_neverHalts c4137M c4137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4137t_closed)⟩
noncomputable def c4138M : Machine 4 := unpackMachine4 10265468677
noncomputable def c4138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c30e333fff2fccbcf200380cd00c40f130f003030c0f303cf3c32
noncomputable def c4138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4138t⟩
theorem c4138t_closed : every (GhostNGram.checkLocal c4138M c4138S 1) c4138t.values = true := by
  decide +kernel
noncomputable def c4138 : VerifiedNonhalting4 := ⟨c4138M,
  GhostNGram.check_neverHalts c4138M c4138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4138t_closed)⟩
noncomputable def c4139M : Machine 4 := unpackMachine4 10265492677
noncomputable def c4139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c30e333fcf2f0cbf32ffc80f13cf00313cc003030c033030f00cd
noncomputable def c4139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4139t⟩
theorem c4139t_closed : every (GhostNGram.checkLocal c4139M c4139S 1) c4139t.values = true := by
  decide +kernel
noncomputable def c4139 : VerifiedNonhalting4 := ⟨c4139M,
  GhostNGram.check_neverHalts c4139M c4139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4139t_closed)⟩
noncomputable def c4140M : Machine 4 := unpackMachine4 10265500677
noncomputable def c4140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33130f0f3c00c4cf000c0c303cc0ff0
noncomputable def c4140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfffc830e333ff3203343cdf0cbcf2
noncomputable def c4140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4140tl c4140tr
noncomputable def c4140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4140t⟩
theorem c4140tl_closed : every (GhostNGram.checkLocal c4140M c4140S 1) c4140tl.values = true := by
  decide +kernel
theorem c4140tr_closed : every (GhostNGram.checkLocal c4140M c4140S 1) c4140tr.values = true := by
  decide +kernel
theorem c4140t_closed : every (GhostNGram.checkLocal c4140M c4140S 1) c4140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4140tl c4140tr (by decide +kernel) c4140tl_closed c4140tr_closed
noncomputable def c4140 : VerifiedNonhalting4 := ⟨c4140M,
  GhostNGram.check_neverHalts c4140M c4140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4140t_closed)⟩
noncomputable def c4141M : Machine 4 := unpackMachine4 10265532677
noncomputable def c4141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c38ccff3cbc32fccbff203c4f3c00c4f3000c0c3030f00fd
noncomputable def c4141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4141t⟩
theorem c4141t_closed : every (GhostNGram.checkLocal c4141M c4141S 1) c4141t.values = true := by
  decide +kernel
noncomputable def c4141 : VerifiedNonhalting4 := ⟨c4141M,
  GhostNGram.check_neverHalts c4141M c4141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4141t_closed)⟩
noncomputable def c4142M : Machine 4 := unpackMachine4 10265540677
noncomputable def c4142tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf3ff030f3c3c3cc3f3000c0c30f0c3cf0
noncomputable def c4142tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf40f1f3c7ff1f0c4f31fff003130c7f31
noncomputable def c4142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c4142tll c4142tlr
noncomputable def c4142trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c8ffdfff7c3203f4cfdf0f4f3dfcf7cfd
noncomputable def c4142trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcffc3bccef03830e3c3bfce
noncomputable def c4142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4142trl c4142trr
noncomputable def c4142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c4142tl c4142tr
noncomputable def c4142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4142t⟩
theorem c4142tll_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142tll.values = true := by
  decide +kernel
theorem c4142tlr_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142tlr.values = true := by
  decide +kernel
theorem c4142tl_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c4142tll c4142tlr (by decide +kernel) c4142tll_closed c4142tlr_closed
theorem c4142trl_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142trl.values = true := by
  decide +kernel
theorem c4142trr_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142trr.values = true := by
  decide +kernel
theorem c4142tr_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4142trl c4142trr (by decide +kernel) c4142trl_closed c4142trr_closed
theorem c4142t_closed : every (GhostNGram.checkLocal c4142M c4142S 1) c4142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c4142tl c4142tr (by decide +kernel) c4142tl_closed c4142tr_closed
noncomputable def c4142 : VerifiedNonhalting4 := ⟨c4142M,
  GhostNGram.check_neverHalts c4142M c4142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4142t_closed)⟩
noncomputable def c4143M : Machine 4 := unpackMachine4 10265556677
noncomputable def c4143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3200c40f103f4c3c00c0c303cc0f3c
noncomputable def c4143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333c30ef3cbff20038c0f
noncomputable def c4143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c4143tl c4143tr
noncomputable def c4143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4143t⟩
theorem c4143tl_closed : every (GhostNGram.checkLocal c4143M c4143S 1) c4143tl.values = true := by
  decide +kernel
theorem c4143tr_closed : every (GhostNGram.checkLocal c4143M c4143S 1) c4143tr.values = true := by
  decide +kernel
theorem c4143t_closed : every (GhostNGram.checkLocal c4143M c4143S 1) c4143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c4143tl c4143tr (by decide +kernel) c4143tl_closed c4143tr_closed
noncomputable def c4143 : VerifiedNonhalting4 := ⟨c4143M,
  GhostNGram.check_neverHalts c4143M c4143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4143t_closed)⟩
noncomputable def c4144M : Machine 4 := unpackMachine4 10265572677
noncomputable def c4144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3d0fc403d00c4cfc3ff00f13cf03f030f0f3000c0c3003c00fc
noncomputable def c4144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcff338f0efc3bfcef03bff2303bf3203f7c32f3c830e
noncomputable def c4144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c4144tl c4144tr
noncomputable def c4144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4144t⟩
theorem c4144tl_closed : every (GhostNGram.checkLocal c4144M c4144S 1) c4144tl.values = true := by
  decide +kernel
theorem c4144tr_closed : every (GhostNGram.checkLocal c4144M c4144S 1) c4144tr.values = true := by
  decide +kernel
theorem c4144t_closed : every (GhostNGram.checkLocal c4144M c4144S 1) c4144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c4144tl c4144tr (by decide +kernel) c4144tl_closed c4144tr_closed
noncomputable def c4144 : VerifiedNonhalting4 := ⟨c4144M,
  GhostNGram.check_neverHalts c4144M c4144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4144t_closed)⟩
noncomputable def c4145M : Machine 4 := unpackMachine4 10265580677
noncomputable def c4145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4f3d00c40f10fc4f3c33f0f3000c0c3030f0ffc
noncomputable def c4145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ff0ef33bfceffcbc0ef0cbf32f3c830e
noncomputable def c4145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4145tl c4145tr
noncomputable def c4145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4145t⟩
theorem c4145tl_closed : every (GhostNGram.checkLocal c4145M c4145S 1) c4145tl.values = true := by
  decide +kernel
theorem c4145tr_closed : every (GhostNGram.checkLocal c4145M c4145S 1) c4145tr.values = true := by
  decide +kernel
theorem c4145t_closed : every (GhostNGram.checkLocal c4145M c4145S 1) c4145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4145tl c4145tr (by decide +kernel) c4145tl_closed c4145tr_closed
noncomputable def c4145 : VerifiedNonhalting4 := ⟨c4145M,
  GhostNGram.check_neverHalts c4145M c4145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4145t_closed)⟩
noncomputable def c4146M : Machine 4 := unpackMachine4 10652644677
noncomputable def c4146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0c3bcf2ffc80c3f0c80f100c8c3c00c03303cf3f32
noncomputable def c4146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4146t⟩
theorem c4146t_closed : every (GhostNGram.checkLocal c4146M c4146S 1) c4146t.values = true := by
  decide +kernel
noncomputable def c4146 : VerifiedNonhalting4 := ⟨c4146M,
  GhostNGram.check_neverHalts c4146M c4146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4146t_closed)⟩
noncomputable def c4147M : Machine 4 := unpackMachine4 11292644677
noncomputable def c4147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf20fc4032f0c8cfc3ff0c3c00c03f03cf00f1
noncomputable def c4147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fcceff380f30c38f0e0038c0ef03bf0e
noncomputable def c4147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4147tl c4147tr
noncomputable def c4147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4147t⟩
theorem c4147tl_closed : every (GhostNGram.checkLocal c4147M c4147S 1) c4147tl.values = true := by
  decide +kernel
theorem c4147tr_closed : every (GhostNGram.checkLocal c4147M c4147S 1) c4147tr.values = true := by
  decide +kernel
theorem c4147t_closed : every (GhostNGram.checkLocal c4147M c4147S 1) c4147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4147tl c4147tr (by decide +kernel) c4147tl_closed c4147tr_closed
noncomputable def c4147 : VerifiedNonhalting4 := ⟨c4147M,
  GhostNGram.check_neverHalts c4147M c4147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4147t_closed)⟩
noncomputable def c4148M : Machine 4 := unpackMachine4 11356644677
noncomputable def c4148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c83f100cbc3233f0ffc00c0c3c3cf00f1
noncomputable def c4148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fcceff380f30c38f0e0038c0ef03bf0e
noncomputable def c4148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4148tl c4148tr
noncomputable def c4148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4148t⟩
theorem c4148tl_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148tl.values = true := by
  decide +kernel
theorem c4148tr_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148tr.values = true := by
  decide +kernel
theorem c4148t_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4148tl c4148tr (by decide +kernel) c4148tl_closed c4148tr_closed
noncomputable def c4148 : VerifiedNonhalting4 := ⟨c4148M,
  GhostNGram.check_neverHalts c4148M c4148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4148t_closed)⟩
noncomputable def c4149M : Machine 4 := unpackMachine4 10655844677
noncomputable def c4149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfffc830e000fc32fcc8f3c00c0c3c03c7cf2
noncomputable def c4149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4149t⟩
theorem c4149t_closed : every (GhostNGram.checkLocal c4149M c4149S 1) c4149t.values = true := by
  decide +kernel
noncomputable def c4149 : VerifiedNonhalting4 := ⟨c4149M,
  GhostNGram.check_neverHalts c4149M c4149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4149t_closed)⟩
noncomputable def c4150M : Machine 4 := unpackMachine4 11295844677
noncomputable def c4150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c80f10fc7c323cf0cfc00c00f030f0ffc
noncomputable def c4150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c033303cf0ffc3bcce003bc0e0c3bfce
noncomputable def c4150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4150tl c4150tr
noncomputable def c4150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4150t⟩
theorem c4150tl_closed : every (GhostNGram.checkLocal c4150M c4150S 1) c4150tl.values = true := by
  decide +kernel
theorem c4150tr_closed : every (GhostNGram.checkLocal c4150M c4150S 1) c4150tr.values = true := by
  decide +kernel
theorem c4150t_closed : every (GhostNGram.checkLocal c4150M c4150S 1) c4150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4150tl c4150tr (by decide +kernel) c4150tl_closed c4150tr_closed
noncomputable def c4150 : VerifiedNonhalting4 := ⟨c4150M,
  GhostNGram.check_neverHalts c4150M c4150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4150t_closed)⟩
noncomputable def c4151M : Machine 4 := unpackMachine4 11359844677
noncomputable def c4151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfffc830e00cfc32fcc8f3c00c0c3c03c7cf2
noncomputable def c4151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4151t⟩
theorem c4151t_closed : every (GhostNGram.checkLocal c4151M c4151S 1) c4151t.values = true := by
  decide +kernel
noncomputable def c4151 : VerifiedNonhalting4 := ⟨c4151M,
  GhostNGram.check_neverHalts c4151M c4151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4151t_closed)⟩
noncomputable def c4152M : Machine 4 := unpackMachine4 10278260677
noncomputable def c4152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf8ccf03343cdf0c803103c4cf000c0c3030f000d
noncomputable def c4152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4152t⟩
theorem c4152t_closed : every (GhostNGram.checkLocal c4152M c4152S 1) c4152t.values = true := by
  decide +kernel
noncomputable def c4152 : VerifiedNonhalting4 := ⟨c4152M,
  GhostNGram.check_neverHalts c4152M c4152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4152t_closed)⟩
noncomputable def c4153M : Machine 4 := unpackMachine4 10278268677
noncomputable def c4153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0c833e03f80f100c0cf030f03cd
noncomputable def c4153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4153t⟩
theorem c4153t_closed : every (GhostNGram.checkLocal c4153M c4153S 1) c4153t.values = true := by
  decide +kernel
noncomputable def c4153 : VerifiedNonhalting4 := ⟨c4153M,
  GhostNGram.check_neverHalts c4153M c4153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4153t_closed)⟩
noncomputable def c4154M : Machine 4 := unpackMachine4 10278292677
noncomputable def c4154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0cf8ccff3cbc32fccbff203c4c3c3cf0cf000c03303fc03cd
noncomputable def c4154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4154t⟩
theorem c4154t_closed : every (GhostNGram.checkLocal c4154M c4154S 1) c4154t.values = true := by
  decide +kernel
noncomputable def c4154 : VerifiedNonhalting4 := ⟨c4154M,
  GhostNGram.check_neverHalts c4154M c4154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4154t_closed)⟩
noncomputable def c4155M : Machine 4 := unpackMachine4 10278300677
noncomputable def c4155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3cdf0c833e30f033100c0cf03fc00f1
noncomputable def c4155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4155t⟩
theorem c4155t_closed : every (GhostNGram.checkLocal c4155M c4155S 1) c4155t.values = true := by
  decide +kernel
noncomputable def c4155 : VerifiedNonhalting4 := ⟨c4155M,
  GhostNGram.check_neverHalts c4155M c4155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4155t_closed)⟩
noncomputable def c4156M : Machine 4 := unpackMachine4 10278332677
noncomputable def c4156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4cfcf3f00f1f3c0c3c00c3c3033c3c3c
noncomputable def c4156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cf3efcf8ccff0cbc3e0ff4ffdfff433e
noncomputable def c4156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4156tl c4156tr
noncomputable def c4156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4156t⟩
theorem c4156tl_closed : every (GhostNGram.checkLocal c4156M c4156S 1) c4156tl.values = true := by
  decide +kernel
theorem c4156tr_closed : every (GhostNGram.checkLocal c4156M c4156S 1) c4156tr.values = true := by
  decide +kernel
theorem c4156t_closed : every (GhostNGram.checkLocal c4156M c4156S 1) c4156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4156tl c4156tr (by decide +kernel) c4156tl_closed c4156tr_closed
noncomputable def c4156 : VerifiedNonhalting4 := ⟨c4156M,
  GhostNGram.check_neverHalts c4156M c4156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4156t_closed)⟩
noncomputable def c4157M : Machine 4 := unpackMachine4 10278340677
noncomputable def c4157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f7cf000c3c3033c0c3c
noncomputable def c4157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3cfbf3e333fc320ff4ffdfff433e
noncomputable def c4157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4157tl c4157tr
noncomputable def c4157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4157t⟩
theorem c4157tl_closed : every (GhostNGram.checkLocal c4157M c4157S 1) c4157tl.values = true := by
  decide +kernel
theorem c4157tr_closed : every (GhostNGram.checkLocal c4157M c4157S 1) c4157tr.values = true := by
  decide +kernel
theorem c4157t_closed : every (GhostNGram.checkLocal c4157M c4157S 1) c4157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4157tl c4157tr (by decide +kernel) c4157tl_closed c4157tr_closed
noncomputable def c4157 : VerifiedNonhalting4 := ⟨c4157M,
  GhostNGram.check_neverHalts c4157M c4157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4157t_closed)⟩
noncomputable def c4158M : Machine 4 := unpackMachine4 10278348677
noncomputable def c4158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff40f10ff4c3c00c0cf0f3c3c3c
noncomputable def c4158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcfe333ff3ef0c833e3cf8cfe
noncomputable def c4158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4158tl c4158tr
noncomputable def c4158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4158t⟩
theorem c4158tl_closed : every (GhostNGram.checkLocal c4158M c4158S 1) c4158tl.values = true := by
  decide +kernel
theorem c4158tr_closed : every (GhostNGram.checkLocal c4158M c4158S 1) c4158tr.values = true := by
  decide +kernel
theorem c4158t_closed : every (GhostNGram.checkLocal c4158M c4158S 1) c4158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4158tl c4158tr (by decide +kernel) c4158tl_closed c4158tr_closed
noncomputable def c4158 : VerifiedNonhalting4 := ⟨c4158M,
  GhostNGram.check_neverHalts c4158M c4158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4158t_closed)⟩
noncomputable def c4159M : Machine 4 := unpackMachine4 10278356677
noncomputable def c4159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc320cf80f100c0cf030f03fd
noncomputable def c4159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4159t⟩
theorem c4159t_closed : every (GhostNGram.checkLocal c4159M c4159S 1) c4159t.values = true := by
  decide +kernel
noncomputable def c4159 : VerifiedNonhalting4 := ⟨c4159M,
  GhostNGram.check_neverHalts c4159M c4159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4159t_closed)⟩
noncomputable def c4160M : Machine 4 := unpackMachine4 10278372677
noncomputable def c4160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc7ffc03c43fc33f3cfc3ff0c3c3fc3ff0f3c0030f0c0cf00fc3c3c
noncomputable def c4160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccffff8ccff3fbf3e33f8ffe0cfbc32f0f8ffdf3f43fdfff4f3e
noncomputable def c4160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4160tl c4160tr
noncomputable def c4160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4160t⟩
theorem c4160tl_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160tl.values = true := by
  decide +kernel
theorem c4160tr_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160tr.values = true := by
  decide +kernel
theorem c4160t_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4160tl c4160tr (by decide +kernel) c4160tl_closed c4160tr_closed
noncomputable def c4160 : VerifiedNonhalting4 := ⟨c4160M,
  GhostNGram.check_neverHalts c4160M c4160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4160t_closed)⟩
noncomputable def c4161M : Machine 4 := unpackMachine4 10278380677
noncomputable def c4161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f13ff0cfcf3f3ffc30f0ff0ffc0cf000c3c30f3c3c3c
noncomputable def c4161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fcfe3cfbf3efffbc32f0f8ffdf3f43fdfff433e
noncomputable def c4161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4161tl c4161tr
noncomputable def c4161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4161t⟩
theorem c4161tl_closed : every (GhostNGram.checkLocal c4161M c4161S 1) c4161tl.values = true := by
  decide +kernel
theorem c4161tr_closed : every (GhostNGram.checkLocal c4161M c4161S 1) c4161tr.values = true := by
  decide +kernel
theorem c4161t_closed : every (GhostNGram.checkLocal c4161M c4161S 1) c4161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4161tl c4161tr (by decide +kernel) c4161tl_closed c4161tr_closed
noncomputable def c4161 : VerifiedNonhalting4 := ⟨c4161M,
  GhostNGram.check_neverHalts c4161M c4161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4161t_closed)⟩
noncomputable def c4162M : Machine 4 := unpackMachine4 10281444677
noncomputable def c4162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf0cf8f3efcf8cf1f3c7c3c00c0c3c03c7c32
noncomputable def c4162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4162t⟩
theorem c4162t_closed : every (GhostNGram.checkLocal c4162M c4162S 1) c4162t.values = true := by
  decide +kernel
noncomputable def c4162 : VerifiedNonhalting4 := ⟨c4162M,
  GhostNGram.check_neverHalts c4162M c4162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4162t_closed)⟩
noncomputable def c4163M : Machine 4 := unpackMachine4 10668644677
noncomputable def c4163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbc320cc8f3c00c033030f00f1
noncomputable def c4163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3c33ef3c8ff2ffc80c3
noncomputable def c4163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4163tl c4163tr
noncomputable def c4163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4163t⟩
theorem c4163tl_closed : every (GhostNGram.checkLocal c4163M c4163S 1) c4163tl.values = true := by
  decide +kernel
theorem c4163tr_closed : every (GhostNGram.checkLocal c4163M c4163S 1) c4163tr.values = true := by
  decide +kernel
theorem c4163t_closed : every (GhostNGram.checkLocal c4163M c4163S 1) c4163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4163tl c4163tr (by decide +kernel) c4163tl_closed c4163tr_closed
noncomputable def c4163 : VerifiedNonhalting4 := ⟨c4163M,
  GhostNGram.check_neverHalts c4163M c4163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4163t_closed)⟩
noncomputable def c4164M : Machine 4 := unpackMachine4 11308644677
noncomputable def c4164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c83320fc7c32fcc8cfc3ff0c3c00c03f03cf00f1
noncomputable def c4164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccf03ccccf0f3ff3ef3f833effcbc3e3cfbffe
noncomputable def c4164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4164tl c4164tr
noncomputable def c4164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4164t⟩
theorem c4164tl_closed : every (GhostNGram.checkLocal c4164M c4164S 1) c4164tl.values = true := by
  decide +kernel
theorem c4164tr_closed : every (GhostNGram.checkLocal c4164M c4164S 1) c4164tr.values = true := by
  decide +kernel
theorem c4164t_closed : every (GhostNGram.checkLocal c4164M c4164S 1) c4164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4164tl c4164tr (by decide +kernel) c4164tl_closed c4164tr_closed
noncomputable def c4164 : VerifiedNonhalting4 := ⟨c4164M,
  GhostNGram.check_neverHalts c4164M c4164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4164t_closed)⟩
noncomputable def c4165M : Machine 4 := unpackMachine4 11372644677
noncomputable def c4165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf23fcbf32f0c833233c8ffc03c4f3c00c0c3c33f03f1
noncomputable def c4165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3fcfefff8f3ef0f833efcf80f3
noncomputable def c4165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4165tl c4165tr
noncomputable def c4165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4165t⟩
theorem c4165tl_closed : every (GhostNGram.checkLocal c4165M c4165S 1) c4165tl.values = true := by
  decide +kernel
theorem c4165tr_closed : every (GhostNGram.checkLocal c4165M c4165S 1) c4165tr.values = true := by
  decide +kernel
theorem c4165t_closed : every (GhostNGram.checkLocal c4165M c4165S 1) c4165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4165tl c4165tr (by decide +kernel) c4165tl_closed c4165tr_closed
noncomputable def c4165 : VerifiedNonhalting4 := ⟨c4165M,
  GhostNGram.check_neverHalts c4165M c4165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4165t_closed)⟩
noncomputable def c4166M : Machine 4 := unpackMachine4 10671844677
noncomputable def c4166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbc320ccbf320cf0f3c00c033030f00f1
noncomputable def c4166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3f0cccf0f3c0c33fcbff20cf8cc3
noncomputable def c4166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4166tl c4166tr
noncomputable def c4166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4166t⟩
theorem c4166tl_closed : every (GhostNGram.checkLocal c4166M c4166S 1) c4166tl.values = true := by
  decide +kernel
theorem c4166tr_closed : every (GhostNGram.checkLocal c4166M c4166S 1) c4166tr.values = true := by
  decide +kernel
theorem c4166t_closed : every (GhostNGram.checkLocal c4166M c4166S 1) c4166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4166tl c4166tr (by decide +kernel) c4166tl_closed c4166tr_closed
noncomputable def c4166 : VerifiedNonhalting4 := ⟨c4166M,
  GhostNGram.check_neverHalts c4166M c4166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4166t_closed)⟩
noncomputable def c4167M : Machine 4 := unpackMachine4 10991844677
noncomputable def c4167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccffcf8cf3f3cfc320cfbc3c00c0c3c03c4f3e
noncomputable def c4167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4167t⟩
theorem c4167t_closed : every (GhostNGram.checkLocal c4167M c4167S 1) c4167t.values = true := by
  decide +kernel
noncomputable def c4167 : VerifiedNonhalting4 := ⟨c4167M,
  GhostNGram.check_neverHalts c4167M c4167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4167t_closed)⟩
noncomputable def c4168M : Machine 4 := unpackMachine4 11311844677
noncomputable def c4168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbffc03c7c32f3f03fc00c0c3c33f0ffc
noncomputable def c4168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcf3f03cccff3fbc333cfbf3e33f8cf3
noncomputable def c4168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c4168tl c4168tr
noncomputable def c4168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4168t⟩
theorem c4168tl_closed : every (GhostNGram.checkLocal c4168M c4168S 1) c4168tl.values = true := by
  decide +kernel
theorem c4168tr_closed : every (GhostNGram.checkLocal c4168M c4168S 1) c4168tr.values = true := by
  decide +kernel
theorem c4168t_closed : every (GhostNGram.checkLocal c4168M c4168S 1) c4168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c4168tl c4168tr (by decide +kernel) c4168tl_closed c4168tr_closed
noncomputable def c4168 : VerifiedNonhalting4 := ⟨c4168M,
  GhostNGram.check_neverHalts c4168M c4168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4168t_closed)⟩
noncomputable def c4169M : Machine 4 := unpackMachine4 10294244677
noncomputable def c4169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323ff00f10fc4f3c00c00f030f0cfc
noncomputable def c4169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3fbffe333c33ef3cbff2f0fbf3e
noncomputable def c4169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c4169tl c4169tr
noncomputable def c4169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4169t⟩
theorem c4169tl_closed : every (GhostNGram.checkLocal c4169M c4169S 1) c4169tl.values = true := by
  decide +kernel
theorem c4169tr_closed : every (GhostNGram.checkLocal c4169M c4169S 1) c4169tr.values = true := by
  decide +kernel
theorem c4169t_closed : every (GhostNGram.checkLocal c4169M c4169S 1) c4169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c4169tl c4169tr (by decide +kernel) c4169tl_closed c4169tr_closed
noncomputable def c4169 : VerifiedNonhalting4 := ⟨c4169M,
  GhostNGram.check_neverHalts c4169M c4169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4169t_closed)⟩
noncomputable def c4170M : Machine 4 := unpackMachine4 10297444677
noncomputable def c4170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fcf2ffc833e03c7c3200c0c3c3cf3f32
noncomputable def c4170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4170t⟩
theorem c4170t_closed : every (GhostNGram.checkLocal c4170M c4170S 1) c4170t.values = true := by
  decide +kernel
noncomputable def c4170 : VerifiedNonhalting4 := ⟨c4170M,
  GhostNGram.check_neverHalts c4170M c4170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4170t_closed)⟩
noncomputable def c4171M : Machine 4 := unpackMachine4 10684644677
noncomputable def c4171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0cfbcf2ffc83c3fcc80f1f0c8c3c00c03303cf00f2
noncomputable def c4171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4171t⟩
theorem c4171t_closed : every (GhostNGram.checkLocal c4171M c4171S 1) c4171t.values = true := by
  decide +kernel
noncomputable def c4171 : VerifiedNonhalting4 := ⟨c4171M,
  GhostNGram.check_neverHalts c4171M c4171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4171t_closed)⟩
noncomputable def c4172M : Machine 4 := unpackMachine4 11324644677
noncomputable def c4172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cbcf20fc7c32fcc8cfc3ff0c3c00c03f03cf00f1
noncomputable def c4172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf3ffbffe0fcccfef3f833effcbc3efcf83fe
noncomputable def c4172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4172tl c4172tr
noncomputable def c4172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4172t⟩
theorem c4172tl_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172tl.values = true := by
  decide +kernel
theorem c4172tr_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172tr.values = true := by
  decide +kernel
theorem c4172t_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4172tl c4172tr (by decide +kernel) c4172tl_closed c4172tr_closed
noncomputable def c4172 : VerifiedNonhalting4 := ⟨c4172M,
  GhostNGram.check_neverHalts c4172M c4172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4172t_closed)⟩
noncomputable def c4173M : Machine 4 := unpackMachine4 11388644677
noncomputable def c4173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f2f0cbf3203c8ffc03c4f3c00c0c3c33f03f1
noncomputable def c4173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cffefff83f333fbcfef0f833efcf83fe
noncomputable def c4173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4173tl c4173tr
noncomputable def c4173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4173t⟩
theorem c4173tl_closed : every (GhostNGram.checkLocal c4173M c4173S 1) c4173tl.values = true := by
  decide +kernel
theorem c4173tr_closed : every (GhostNGram.checkLocal c4173M c4173S 1) c4173tr.values = true := by
  decide +kernel
theorem c4173t_closed : every (GhostNGram.checkLocal c4173M c4173S 1) c4173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4173tl c4173tr (by decide +kernel) c4173tl_closed c4173tr_closed
noncomputable def c4173 : VerifiedNonhalting4 := ⟨c4173M,
  GhostNGram.check_neverHalts c4173M c4173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4173t_closed)⟩
noncomputable def c4174M : Machine 4 := unpackMachine4 10687844677
noncomputable def c4174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c33ef3cbff2030c0f1f0c8c3c00c03303cf3f32
noncomputable def c4174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4174t⟩
theorem c4174t_closed : every (GhostNGram.checkLocal c4174M c4174S 1) c4174t.values = true := by
  decide +kernel
noncomputable def c4174 : VerifiedNonhalting4 := ⟨c4174M,
  GhostNGram.check_neverHalts c4174M c4174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4174t_closed)⟩
noncomputable def c4175M : Machine 4 := unpackMachine4 11327844677
noncomputable def c4175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc80f10fc7c323cf0cfc00c03f030f0ffc
noncomputable def c4175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffff80f3333ff3effcbc3e0cfbcfe
noncomputable def c4175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4175tl c4175tr
noncomputable def c4175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4175t⟩
theorem c4175tl_closed : every (GhostNGram.checkLocal c4175M c4175S 1) c4175tl.values = true := by
  decide +kernel
theorem c4175tr_closed : every (GhostNGram.checkLocal c4175M c4175S 1) c4175tr.values = true := by
  decide +kernel
theorem c4175t_closed : every (GhostNGram.checkLocal c4175M c4175S 1) c4175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4175tl c4175tr (by decide +kernel) c4175tl_closed c4175tr_closed
noncomputable def c4175 : VerifiedNonhalting4 := ⟨c4175M,
  GhostNGram.check_neverHalts c4175M c4175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4175t_closed)⟩
noncomputable def c4176M : Machine 4 := unpackMachine4 11391844677
noncomputable def c4176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3203c43f1f0c8cfc00c0c3c3cf0ffc
noncomputable def c4176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffff80f3333ff3effcbc3e0cfbcfe
noncomputable def c4176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4176tl c4176tr
noncomputable def c4176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4176t⟩
theorem c4176tl_closed : every (GhostNGram.checkLocal c4176M c4176S 1) c4176tl.values = true := by
  decide +kernel
theorem c4176tr_closed : every (GhostNGram.checkLocal c4176M c4176S 1) c4176tr.values = true := by
  decide +kernel
theorem c4176t_closed : every (GhostNGram.checkLocal c4176M c4176S 1) c4176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4176tl c4176tr (by decide +kernel) c4176tl_closed c4176tr_closed
noncomputable def c4176 : VerifiedNonhalting4 := ⟨c4176M,
  GhostNGram.check_neverHalts c4176M c4176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4176t_closed)⟩
noncomputable def c4177M : Machine 4 := unpackMachine4 11587044677
noncomputable def c4177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c003f3cbff20c3c0f1f0c8c3c00c03303cf3f32
noncomputable def c4177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4177t⟩
theorem c4177t_closed : every (GhostNGram.checkLocal c4177M c4177S 1) c4177t.values = true := by
  decide +kernel
noncomputable def c4177 : VerifiedNonhalting4 := ⟨c4177M,
  GhostNGram.check_neverHalts c4177M c4177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4177t_closed)⟩
noncomputable def c4178M : Machine 4 := unpackMachine4 11651060677
noncomputable def c4178t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c30cf3c0c800cd00f340c03003c4003100cc430f0000c030300c0f0000d
noncomputable def c4178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c4178t⟩
theorem c4178t_closed : every (GhostNGram.checkLocal c4178M c4178S 2) c4178t.values = true := by
  decide +kernel
noncomputable def c4178 : VerifiedNonhalting4 := ⟨c4178M,
  GhostNGram.check_neverHalts c4178M c4178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4178t_closed)⟩
noncomputable def c4179M : Machine 4 := unpackMachine4 11651076677
noncomputable def c4179t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c30cf0300c030300c3c00f100f34303c000c030f000cc4f032
noncomputable def c4179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c4179t⟩
theorem c4179t_closed : every (GhostNGram.checkLocal c4179M c4179S 2) c4179t.values = true := by
  decide +kernel
noncomputable def c4179 : VerifiedNonhalting4 := ⟨c4179M,
  GhostNGram.check_neverHalts c4179M c4179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4179t_closed)⟩
noncomputable def c4180M : Machine 4 := unpackMachine4 11651092677
noncomputable def c4180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc4c3c3cf00313cc0cf000c0c300cc0ff0
noncomputable def c4180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0030c3cccffccbcf203343cdf0cbff2
noncomputable def c4180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4180tl c4180tr
noncomputable def c4180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4180t⟩
theorem c4180tl_closed : every (GhostNGram.checkLocal c4180M c4180S 1) c4180tl.values = true := by
  decide +kernel
theorem c4180tr_closed : every (GhostNGram.checkLocal c4180M c4180S 1) c4180tr.values = true := by
  decide +kernel
theorem c4180t_closed : every (GhostNGram.checkLocal c4180M c4180S 1) c4180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4180tl c4180tr (by decide +kernel) c4180tl_closed c4180tr_closed
noncomputable def c4180 : VerifiedNonhalting4 := ⟨c4180M,
  GhostNGram.check_neverHalts c4180M c4180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4180t_closed)⟩
noncomputable def c4181M : Machine 4 := unpackMachine4 11651100677
noncomputable def c4181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c4181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf000c30f333fcf20f37c32fccbff2
noncomputable def c4181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4181tl c4181tr
noncomputable def c4181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4181t⟩
theorem c4181tl_closed : every (GhostNGram.checkLocal c4181M c4181S 1) c4181tl.values = true := by
  decide +kernel
theorem c4181tr_closed : every (GhostNGram.checkLocal c4181M c4181S 1) c4181tr.values = true := by
  decide +kernel
theorem c4181t_closed : every (GhostNGram.checkLocal c4181M c4181S 1) c4181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4181tl c4181tr (by decide +kernel) c4181tl_closed c4181tr_closed
noncomputable def c4181 : VerifiedNonhalting4 := ⟨c4181M,
  GhostNGram.check_neverHalts c4181M c4181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4181t_closed)⟩
noncomputable def c4182M : Machine 4 := unpackMachine4 11651108677
noncomputable def c4182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3430d00c433103c4ff030f0f3000c0c3033c0f3c
noncomputable def c4182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf000c0c30c3ff32f3cbc320f340320ccbff2
noncomputable def c4182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4182tl c4182tr
noncomputable def c4182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4182t⟩
theorem c4182tl_closed : every (GhostNGram.checkLocal c4182M c4182S 1) c4182tl.values = true := by
  decide +kernel
theorem c4182tr_closed : every (GhostNGram.checkLocal c4182M c4182S 1) c4182tr.values = true := by
  decide +kernel
theorem c4182t_closed : every (GhostNGram.checkLocal c4182M c4182S 1) c4182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4182tl c4182tr (by decide +kernel) c4182tl_closed c4182tr_closed
noncomputable def c4182 : VerifiedNonhalting4 := ⟨c4182M,
  GhostNGram.check_neverHalts c4182M c4182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4182t_closed)⟩
noncomputable def c4183M : Machine 4 := unpackMachine4 11651140677
noncomputable def c4183tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f40331003c4303c000c3f0300c3c3f031
noncomputable def c4183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33c0c0300c3c03fd0c3f4f0fdfc3f4f032
noncomputable def c4183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c4183tl c4183tr
noncomputable def c4183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c4183t⟩
theorem c4183tl_closed : every (GhostNGram.checkLocal c4183M c4183S 2) c4183tl.values = true := by
  decide +kernel
theorem c4183tr_closed : every (GhostNGram.checkLocal c4183M c4183S 2) c4183tr.values = true := by
  decide +kernel
theorem c4183t_closed : every (GhostNGram.checkLocal c4183M c4183S 2) c4183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c4183tl c4183tr (by decide +kernel) c4183tl_closed c4183tr_closed
noncomputable def c4183 : VerifiedNonhalting4 := ⟨c4183M,
  GhostNGram.check_neverHalts c4183M c4183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4183t_closed)⟩
noncomputable def c4184M : Machine 4 := unpackMachine4 11651156677
noncomputable def c4184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf103f4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c4184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cc0f0c3cf0fffc8003f0cbf32f3c800f
noncomputable def c4184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4184tl c4184tr
noncomputable def c4184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4184t⟩
theorem c4184tl_closed : every (GhostNGram.checkLocal c4184M c4184S 1) c4184tl.values = true := by
  decide +kernel
theorem c4184tr_closed : every (GhostNGram.checkLocal c4184M c4184S 1) c4184tr.values = true := by
  decide +kernel
theorem c4184t_closed : every (GhostNGram.checkLocal c4184M c4184S 1) c4184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4184tl c4184tr (by decide +kernel) c4184tl_closed c4184tr_closed
noncomputable def c4184 : VerifiedNonhalting4 := ⟨c4184M,
  GhostNGram.check_neverHalts c4184M c4184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4184t_closed)⟩
noncomputable def c4185M : Machine 4 := unpackMachine4 11651188677
noncomputable def c4185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf103f4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c4185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c30c3cccf0fcbff2f0cbf32f3c8003
noncomputable def c4185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4185tl c4185tr
noncomputable def c4185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4185t⟩
theorem c4185tl_closed : every (GhostNGram.checkLocal c4185M c4185S 1) c4185tl.values = true := by
  decide +kernel
theorem c4185tr_closed : every (GhostNGram.checkLocal c4185M c4185S 1) c4185tr.values = true := by
  decide +kernel
theorem c4185t_closed : every (GhostNGram.checkLocal c4185M c4185S 1) c4185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4185tl c4185tr (by decide +kernel) c4185tl_closed c4185tr_closed
noncomputable def c4185 : VerifiedNonhalting4 := ⟨c4185M,
  GhostNGram.check_neverHalts c4185M c4185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4185t_closed)⟩
noncomputable def c4186M : Machine 4 := unpackMachine4 11651196677
noncomputable def c4186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c4186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c30c3cccff3cbff20ff7c32fcc8003
noncomputable def c4186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4186tl c4186tr
noncomputable def c4186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4186t⟩
theorem c4186tl_closed : every (GhostNGram.checkLocal c4186M c4186S 1) c4186tl.values = true := by
  decide +kernel
theorem c4186tr_closed : every (GhostNGram.checkLocal c4186M c4186S 1) c4186tr.values = true := by
  decide +kernel
theorem c4186t_closed : every (GhostNGram.checkLocal c4186M c4186S 1) c4186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4186tl c4186tr (by decide +kernel) c4186tl_closed c4186tr_closed
noncomputable def c4186 : VerifiedNonhalting4 := ⟨c4186M,
  GhostNGram.check_neverHalts c4186M c4186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4186t_closed)⟩
noncomputable def c4187M : Machine 4 := unpackMachine4 11721444677
noncomputable def c4187t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c0c030330c030f3c0c80332000c0303c003c4030e
noncomputable def c4187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c4187t⟩
theorem c4187t_closed : every (GhostNGram.checkLocal c4187M c4187S 2) c4187t.values = true := by
  decide +kernel
noncomputable def c4187 : VerifiedNonhalting4 := ⟨c4187M,
  GhostNGram.check_neverHalts c4187M c4187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4187t_closed)⟩
noncomputable def c4188M : Machine 4 := unpackMachine4 11734244677
noncomputable def c4188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbc320cc80f100c0c3c3cf0032
noncomputable def c4188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c003ffc800e0c380c3
noncomputable def c4188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4188tl c4188tr
noncomputable def c4188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4188t⟩
theorem c4188tl_closed : every (GhostNGram.checkLocal c4188M c4188S 1) c4188tl.values = true := by
  decide +kernel
theorem c4188tr_closed : every (GhostNGram.checkLocal c4188M c4188S 1) c4188tr.values = true := by
  decide +kernel
theorem c4188t_closed : every (GhostNGram.checkLocal c4188M c4188S 1) c4188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4188tl c4188tr (by decide +kernel) c4188tl_closed c4188tr_closed
noncomputable def c4188 : VerifiedNonhalting4 := ⟨c4188M,
  GhostNGram.check_neverHalts c4188M c4188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4188t_closed)⟩
noncomputable def c4189M : Machine 4 := unpackMachine4 11766244677
noncomputable def c4189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccbf320fc4032f0c8cfc3ff0c3c00c00f03cf00f1
noncomputable def c4189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf000c0c30c3ff3ef3fbc3effc803e0cfbffe
noncomputable def c4189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4189tl c4189tr
noncomputable def c4189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4189t⟩
theorem c4189tl_closed : every (GhostNGram.checkLocal c4189M c4189S 1) c4189tl.values = true := by
  decide +kernel
theorem c4189tr_closed : every (GhostNGram.checkLocal c4189M c4189S 1) c4189tr.values = true := by
  decide +kernel
theorem c4189t_closed : every (GhostNGram.checkLocal c4189M c4189S 1) c4189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4189tl c4189tr (by decide +kernel) c4189tl_closed c4189tr_closed
noncomputable def c4189 : VerifiedNonhalting4 := ⟨c4189M,
  GhostNGram.check_neverHalts c4189M c4189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4189t_closed)⟩
noncomputable def c4190M : Machine 4 := unpackMachine4 11769444677
noncomputable def c4190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbc320cc80f100c0c3c3cf0032
noncomputable def c4190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c003ffc803e0cf80c3
noncomputable def c4190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4190tl c4190tr
noncomputable def c4190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4190t⟩
theorem c4190tl_closed : every (GhostNGram.checkLocal c4190M c4190S 1) c4190tl.values = true := by
  decide +kernel
theorem c4190tr_closed : every (GhostNGram.checkLocal c4190M c4190S 1) c4190tr.values = true := by
  decide +kernel
theorem c4190t_closed : every (GhostNGram.checkLocal c4190M c4190S 1) c4190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4190tl c4190tr (by decide +kernel) c4190tl_closed c4190tr_closed
noncomputable def c4190 : VerifiedNonhalting4 := ⟨c4190M,
  GhostNGram.check_neverHalts c4190M c4190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4190t_closed)⟩
noncomputable def c4191M : Machine 4 := unpackMachine4 11907044677
noncomputable def c4191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfffc80030c3fc32fcc8f3c00c0c3c03c7cf2
noncomputable def c4191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4191t⟩
theorem c4191t_closed : every (GhostNGram.checkLocal c4191M c4191S 1) c4191t.values = true := by
  decide +kernel
noncomputable def c4191 : VerifiedNonhalting4 := ⟨c4191M,
  GhostNGram.check_neverHalts c4191M c4191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4191t_closed)⟩
noncomputable def c4192M : Machine 4 := unpackMachine4 11971052677
noncomputable def c4192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc3200c40f10334c3c0cf0f3000c0c3000f0f3c
noncomputable def c4192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf0c3c0cf333fff2000fcf2fcc8cf23fc8303
noncomputable def c4192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c4192tl c4192tr
noncomputable def c4192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4192t⟩
theorem c4192tl_closed : every (GhostNGram.checkLocal c4192M c4192S 1) c4192tl.values = true := by
  decide +kernel
theorem c4192tr_closed : every (GhostNGram.checkLocal c4192M c4192S 1) c4192tr.values = true := by
  decide +kernel
theorem c4192t_closed : every (GhostNGram.checkLocal c4192M c4192S 1) c4192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c4192tl c4192tr (by decide +kernel) c4192tl_closed c4192tr_closed
noncomputable def c4192 : VerifiedNonhalting4 := ⟨c4192M,
  GhostNGram.check_neverHalts c4192M c4192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4192t_closed)⟩
noncomputable def c4193M : Machine 4 := unpackMachine4 11971060677
noncomputable def c4193tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6520000183410600038150000e920a060ca00002810000000ca060c8000060d64180000a040029dd2ba08336001f2e19428000180000000006020c28000180000a00016329060000281
noncomputable def c4193tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3ba45c002800772f01560000e0990600f986da41803e61b40001dd24038320001d99410600eedc9002077499740003a57815a418000e0560ca00038156418000287410600f986d
noncomputable def c4193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1719597545493) c4193tl c4193tr
noncomputable def c4193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ba403b80038000), (unpackWindows 9 3 5 0x419465210640008520c641808300028000), c4193t⟩
theorem c4193tl_closed : every (GhostNGram.checkLocal c4193M c4193S 2) c4193tl.values = true := by
  decide +kernel
theorem c4193tr_closed : every (GhostNGram.checkLocal c4193M c4193S 2) c4193tr.values = true := by
  decide +kernel
theorem c4193t_closed : every (GhostNGram.checkLocal c4193M c4193S 2) c4193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1719597545493) c4193tl c4193tr (by decide +kernel) c4193tl_closed c4193tr_closed
noncomputable def c4193 : VerifiedNonhalting4 := ⟨c4193M,
  GhostNGram.check_neverHalts c4193M c4193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4193t_closed)⟩
noncomputable def c4194M : Machine 4 := unpackMachine4 11971092677
noncomputable def c4194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f3c00c4f3000c0c300cc0c3c
noncomputable def c4194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333fff2f0cbf32f3c8003
noncomputable def c4194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4194tl c4194tr
noncomputable def c4194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4194t⟩
theorem c4194tl_closed : every (GhostNGram.checkLocal c4194M c4194S 1) c4194tl.values = true := by
  decide +kernel
theorem c4194tr_closed : every (GhostNGram.checkLocal c4194M c4194S 1) c4194tr.values = true := by
  decide +kernel
theorem c4194t_closed : every (GhostNGram.checkLocal c4194M c4194S 1) c4194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4194tl c4194tr (by decide +kernel) c4194tl_closed c4194tr_closed
noncomputable def c4194 : VerifiedNonhalting4 := ⟨c4194M,
  GhostNGram.check_neverHalts c4194M c4194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4194t_closed)⟩
noncomputable def c4195M : Machine 4 := unpackMachine4 11971108677
noncomputable def c4195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10334f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c4195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0c30c3cccff3cbff2f0c8332fcc8003
noncomputable def c4195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4195tl c4195tr
noncomputable def c4195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4195t⟩
theorem c4195tl_closed : every (GhostNGram.checkLocal c4195M c4195S 1) c4195tl.values = true := by
  decide +kernel
theorem c4195tr_closed : every (GhostNGram.checkLocal c4195M c4195S 1) c4195tr.values = true := by
  decide +kernel
theorem c4195t_closed : every (GhostNGram.checkLocal c4195M c4195S 1) c4195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4195tl c4195tr (by decide +kernel) c4195tl_closed c4195tr_closed
noncomputable def c4195 : VerifiedNonhalting4 := ⟨c4195M,
  GhostNGram.check_neverHalts c4195M c4195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4195t_closed)⟩
noncomputable def c4196M : Machine 4 := unpackMachine4 11971132677
noncomputable def c4196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c30f333fff2fccbcf2000c0fd00c40f130f003030c0f303cf3c32
noncomputable def c4196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4196t⟩
theorem c4196t_closed : every (GhostNGram.checkLocal c4196M c4196S 1) c4196t.values = true := by
  decide +kernel
noncomputable def c4196 : VerifiedNonhalting4 := ⟨c4196M,
  GhostNGram.check_neverHalts c4196M c4196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4196t_closed)⟩
noncomputable def c4197M : Machine 4 := unpackMachine4 11971140677
noncomputable def c4197tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6d620001a3411680038950000e920a062da80002810000000ca062d8800068d6c5a0000a040029dd2ba08b76001f2e1b528000180000000006022d28000180000a0001632b168000281
noncomputable def c4197tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3ba45c002800772f01560000e09b1680f98edac5a03e63b40001dd24038b62001db9411680eedc900227749b740003a57895ac5a000e2562da80038956c5a0002a7411680f98ed
noncomputable def c4197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1861465684117) c4197tl c4197tr
noncomputable def c4197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ba403b80038000), (unpackWindows 9 3 5 0x45b56d6316c4008d62d6c5a08b40028000), c4197t⟩
theorem c4197tl_closed : every (GhostNGram.checkLocal c4197M c4197S 2) c4197tl.values = true := by
  decide +kernel
theorem c4197tr_closed : every (GhostNGram.checkLocal c4197M c4197S 2) c4197tr.values = true := by
  decide +kernel
theorem c4197t_closed : every (GhostNGram.checkLocal c4197M c4197S 2) c4197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1861465684117) c4197tl c4197tr (by decide +kernel) c4197tl_closed c4197tr_closed
noncomputable def c4197 : VerifiedNonhalting4 := ⟨c4197M,
  GhostNGram.check_neverHalts c4197M c4197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4197t_closed)⟩
noncomputable def c4198M : Machine 4 := unpackMachine4 11971188677
noncomputable def c4198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf103f4f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c4198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c30c3cccf0fcbff2f0cbf32f3c8003
noncomputable def c4198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4198tl c4198tr
noncomputable def c4198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4198t⟩
theorem c4198tl_closed : every (GhostNGram.checkLocal c4198M c4198S 1) c4198tl.values = true := by
  decide +kernel
theorem c4198tr_closed : every (GhostNGram.checkLocal c4198M c4198S 1) c4198tr.values = true := by
  decide +kernel
theorem c4198t_closed : every (GhostNGram.checkLocal c4198M c4198S 1) c4198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4198tl c4198tr (by decide +kernel) c4198tl_closed c4198tr_closed
noncomputable def c4198 : VerifiedNonhalting4 := ⟨c4198M,
  GhostNGram.check_neverHalts c4198M c4198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4198t_closed)⟩
noncomputable def c4199M : Machine 4 := unpackMachine4 12035044677
noncomputable def c4199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf000fcf2ffc80c30cc8032f0c8f3c00c0c3c03c7f32
noncomputable def c4199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4199t⟩
theorem c4199t_closed : every (GhostNGram.checkLocal c4199M c4199S 1) c4199t.values = true := by
  decide +kernel
noncomputable def c4199 : VerifiedNonhalting4 := ⟨c4199M,
  GhostNGram.check_neverHalts c4199M c4199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4199t_closed)⟩
noncomputable def c4200M : Machine 4 := unpackMachine4 12227060677
noncomputable def c4200t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33cf032030cc030f003c4030d000c033300c0f00ccd
noncomputable def c4200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c4200t⟩
theorem c4200t_closed : every (GhostNGram.checkLocal c4200M c4200S 2) c4200t.values = true := by
  decide +kernel
noncomputable def c4200 : VerifiedNonhalting4 := ⟨c4200M,
  GhostNGram.check_neverHalts c4200M c4200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4200t_closed)⟩
noncomputable def c4201M : Machine 4 := unpackMachine4 12227092677
noncomputable def c4201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c30f333fff2fccbcf200cc0cd3cf00f13cc003030c033030f3c32
noncomputable def c4201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4201t⟩
theorem c4201t_closed : every (GhostNGram.checkLocal c4201M c4201S 1) c4201t.values = true := by
  decide +kernel
noncomputable def c4201 : VerifiedNonhalting4 := ⟨c4201M,
  GhostNGram.check_neverHalts c4201M c4201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4201t_closed)⟩
noncomputable def c4202M : Machine 4 := unpackMachine4 12227108677
noncomputable def c4202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f10334c3c00c0c303cc0f3c
noncomputable def c4202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333c033fccbcf2ffc80f3
noncomputable def c4202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4202tl c4202tr
noncomputable def c4202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4202t⟩
theorem c4202tl_closed : every (GhostNGram.checkLocal c4202M c4202S 1) c4202tl.values = true := by
  decide +kernel
theorem c4202tr_closed : every (GhostNGram.checkLocal c4202M c4202S 1) c4202tr.values = true := by
  decide +kernel
theorem c4202t_closed : every (GhostNGram.checkLocal c4202M c4202S 1) c4202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4202tl c4202tr (by decide +kernel) c4202tl_closed c4202tr_closed
noncomputable def c4202 : VerifiedNonhalting4 := ⟨c4202M,
  GhostNGram.check_neverHalts c4202M c4202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4202t_closed)⟩
noncomputable def c4203M : Machine 4 := unpackMachine4 12227132677
noncomputable def c4203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccfffcbf32f3c803303f4f3c03c4f3000c0c3030f3c32
noncomputable def c4203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4203t⟩
theorem c4203t_closed : every (GhostNGram.checkLocal c4203M c4203S 1) c4203t.values = true := by
  decide +kernel
noncomputable def c4203 : VerifiedNonhalting4 := ⟨c4203M,
  GhostNGram.check_neverHalts c4203M c4203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4203t_closed)⟩
noncomputable def c4204M : Machine 4 := unpackMachine4 12227140677
noncomputable def c4204tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x12e953b422dfba54ed08b7e774bb422df80eeec8db7e03bbb236df9dd2ed08b7e001fae22df8000b9cdb7e0002e71b928000180000000006022d28000180000a000163000480eeec8
noncomputable def c4204tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b98800068d6c5a000e2540000003281cc5a0000a062dc80002818b620001a362dfd294ed0db7f4a53b436dfca94ed000132a53b422dfca94ed000134a53b41b168000281
noncomputable def c4204tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3770908233424) c4204tlll c4204tllr
noncomputable def c4204tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b6ba54fd16c5b2a53f441b69dd2fd16c5a03bbf25b169dd2fd16c5ae953f44000529dda56c5a001fee40001dddda58b72000e255b168000c9d00012a776941b68007fb9
noncomputable def c4204tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22d8ca946f5db632a51bd76d8ba546f5db627749bd62d8ba546f50036e951bd76d880ee6f5003603b9bd62d880076f56c5b4a53f441b6d294fd18b6203b9bd62d89dd26f5
noncomputable def c4204tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 117787152337) c4204tlrl c4204tlrr
noncomputable def c4204tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3510733125781) c4204tll c4204tlr
noncomputable def c4204trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b16ca9d8fdcc5b2a763f7316ba5d8fd06da77763f5b16ba5d8fd06dae9763f731680fd8fd6c5a77763f400dd2946f58b634a51bd76d8d2946f56c5a03f63f73169ddd8fd
noncomputable def c4204trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x36d89dd2a376e62774a8dc002800772f00014a5120c00000ee9178b62774a8ddbfb80003820000774920c1b6d29d8fd6c5b4a763f7316d29d8fd01560000e080004a94483
noncomputable def c4204trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 117787187453) c4204trll c4204trlr
noncomputable def c4204trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22dcba54a476c5b4a5291f316ba54a4700374a528ddb16ba54a4706dae95291e2d8d294a37db634a528ddb98ca94a378b632a528df6d8ca94a3700372a528ddb98d294a37
noncomputable def c4204trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x331680ee97f06da03ba5fc0005294a6fcc5b4a5299c0003a54a6f6c5a03ba5fdb16ca94a67cc5b2a5299e2df800775f06db4a5291e2dcd294a47db7e001dd7db16d294a67
noncomputable def c4204trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3510819703367) c4204trrl c4204trrr
noncomputable def c4204tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3655150135) c4204trl c4204trr
noncomputable def c4204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3702081269) c4204tl c4204tr
noncomputable def c4204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x14a5254a3a543ba403b80038000), (unpackWindows 12 3 5 0xdb7f16fc00dc5b96e63b6c62d8836dcc5ad8b40028000), c4204t⟩
theorem c4204tlll_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204tlll.values = true := by
  decide +kernel
theorem c4204tllr_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204tllr.values = true := by
  decide +kernel
theorem c4204tll_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3770908233424) c4204tlll c4204tllr (by decide +kernel) c4204tlll_closed c4204tllr_closed
theorem c4204tlrl_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204tlrl.values = true := by
  decide +kernel
theorem c4204tlrr_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204tlrr.values = true := by
  decide +kernel
theorem c4204tlr_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 117787152337) c4204tlrl c4204tlrr (by decide +kernel) c4204tlrl_closed c4204tlrr_closed
theorem c4204tl_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3510733125781) c4204tll c4204tlr (by decide +kernel) c4204tll_closed c4204tlr_closed
theorem c4204trll_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204trll.values = true := by
  decide +kernel
theorem c4204trlr_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204trlr.values = true := by
  decide +kernel
theorem c4204trl_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 117787187453) c4204trll c4204trlr (by decide +kernel) c4204trll_closed c4204trlr_closed
theorem c4204trrl_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204trrl.values = true := by
  decide +kernel
theorem c4204trrr_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204trrr.values = true := by
  decide +kernel
theorem c4204trr_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3510819703367) c4204trrl c4204trrr (by decide +kernel) c4204trrl_closed c4204trrr_closed
theorem c4204tr_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3655150135) c4204trl c4204trr (by decide +kernel) c4204trl_closed c4204trr_closed
theorem c4204t_closed : every (GhostNGram.checkLocal c4204M c4204S 2) c4204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3702081269) c4204tl c4204tr (by decide +kernel) c4204tl_closed c4204tr_closed
noncomputable def c4204 : VerifiedNonhalting4 := ⟨c4204M,
  GhostNGram.check_neverHalts c4204M c4204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4204t_closed)⟩
noncomputable def c4205M : Machine 4 := unpackMachine4 12291060677
noncomputable def c4205tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf331000c43331cccc7f0f0000c030303c3c0303c
noncomputable def c4205tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033700cd30337000d003c700f10003400cd
noncomputable def c4205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c4205tll c4205tlr
noncomputable def c4205trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33c30cccc33f30ccf032ccf34f3cdfcf340c33
noncomputable def c4205trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33fc30f0c33f030f3f0cffc3300c3cc30f
noncomputable def c4205tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212019) c4205trl c4205trr
noncomputable def c4205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c4205tl c4205tr
noncomputable def c4205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4205t⟩
theorem c4205tll_closed : every (GhostNGram.checkLocal c4205M c4205S 2) c4205tll.values = true := by
  decide +kernel
theorem c4205tlr_closed : every (GhostNGram.checkLocal c4205M c4205S 2) c4205tlr.values = true := by
  decide +kernel
theorem c4205tl_closed : every (GhostNGram.checkLocal c4205M c4205S 2) c4205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c4205tll c4205tlr (by decide +kernel) c4205tll_closed c4205tlr_closed
theorem c4205trl_closed : every (GhostNGram.checkLocal c4205M c4205S 2) c4205trl.values = true := by
  decide +kernel
theorem c4205trr_closed : every (GhostNGram.checkLocal c4205M c4205S 2) c4205trr.values = true := by
  decide +kernel
theorem c4205tr_closed : every (GhostNGram.checkLocal c4205M c4205S 2) c4205tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212019) c4205trl c4205trr (by decide +kernel) c4205trl_closed c4205trr_closed
theorem c4205t_closed : every (GhostNGram.checkLocal c4205M c4205S 2) c4205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c4205tl c4205tr (by decide +kernel) c4205tl_closed c4205tr_closed
noncomputable def c4205 : VerifiedNonhalting4 := ⟨c4205M,
  GhostNGram.check_neverHalts c4205M c4205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4205t_closed)⟩
noncomputable def c4206M : Machine 4 := unpackMachine4 12291076677
noncomputable def c4206tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x9ecb18de04d7ae963782b5eba58de0ad7a774b78009e9dd2de04d7a774b78009eba58de04d7a03bb72009e8007db8ad7a001f6e135e8000b9c00000000600002800058cad7a0002e72b5e80eedc8
noncomputable def c4206tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b5aba58eb1026ae963ac535aba58eb14d6a774bac6b5a80eeeb1026a774bac6b5a9dd2eb1ad6a001fac40000003281026a001fac535ee318de0ad7b2c6378009ee318de0ad7b8c6378135a80eeeb1
noncomputable def c4206tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1331115953632) c4206tlll c4206tllr
noncomputable def c4206tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b5a9ddb875026a776e1d535a9ddb8754d6a03ee1d4004e318ee1001203ee1d6b5a80fb8750012e963b86b5ae318eb1001203bbb2409ae318eb14d6b2c63ac6b5acb18eb14d6b8c63ac4004cb18ee1
noncomputable def c4206tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xaf6e0000e080001dd2483ad6b8c6e1d409ae31b8754d6b8c6e1d40558000382ad6b2c6e1d409acb1b8754d6b2c6e1d6b5aba5b875026ae96e1d535aba5b87500132c6e1d4004e31b875
noncomputable def c4206tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1269151861) c4206tlrl c4206tlrr
noncomputable def c4206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41552023217) c4206tll c4206tlr
noncomputable def c4206trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x135aba4cac30012e932b0c09aba4cac34d6a7732b0eb5a80ecac3026a7732b0eb5a9dccac3001203b2b0c0006318c27000a001dcbc0003a58c2700018c6120c00000ee91700012c6309d35a80ecac3
noncomputable def c4206trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x12e96315c09aba58c574d6a774b15c0049dd2c57026a774b15eb5a9dd2c574d6b8c32b0c004e30cac3026b8c32b0d35acb0cac300132c32b0c09acb0cac3ad6b2c32b0eb5ae30cac3
noncomputable def c4206trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979292039875) c4206trll c4206trlr
noncomputable def c4206trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b5800ee66fad60001d9bd35800ee66fad7a001dd7eb5ae318c574d7a001dd7c098000766f026b8c6315eb5acb18c5700138c6315c09acb18c57ad6ae96315c004cb18c574d6b2c6315d35ae318c57
noncomputable def c4206trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4d6a03ba5deb5a80ee977ad618c619bc098631866f4d618c619bc09a80ee9774d612c619beb583a5866f02612c619bc0983a5866f4d6077499beb581dd266f4d60e9619beb584b1866f
noncomputable def c4206trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40833459823) c4206trrl c4206trrr
noncomputable def c4206tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1330024647767) c4206trl c4206trr
noncomputable def c4206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78742659) c4206tl c4206tr
noncomputable def c4206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x18c6258c3a583ba403b80038000), (unpackWindows 8 3 5 0xad7a9af6b5aa6b5026a00240028000), c4206t⟩
theorem c4206tlll_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206tlll.values = true := by
  decide +kernel
theorem c4206tllr_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206tllr.values = true := by
  decide +kernel
theorem c4206tll_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1331115953632) c4206tlll c4206tllr (by decide +kernel) c4206tlll_closed c4206tllr_closed
theorem c4206tlrl_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206tlrl.values = true := by
  decide +kernel
theorem c4206tlrr_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206tlrr.values = true := by
  decide +kernel
theorem c4206tlr_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1269151861) c4206tlrl c4206tlrr (by decide +kernel) c4206tlrl_closed c4206tlrr_closed
theorem c4206tl_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41552023217) c4206tll c4206tlr (by decide +kernel) c4206tll_closed c4206tlr_closed
theorem c4206trll_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206trll.values = true := by
  decide +kernel
theorem c4206trlr_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206trlr.values = true := by
  decide +kernel
theorem c4206trl_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979292039875) c4206trll c4206trlr (by decide +kernel) c4206trll_closed c4206trlr_closed
theorem c4206trrl_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206trrl.values = true := by
  decide +kernel
theorem c4206trrr_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206trrr.values = true := by
  decide +kernel
theorem c4206trr_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40833459823) c4206trrl c4206trrr (by decide +kernel) c4206trrl_closed c4206trrr_closed
theorem c4206tr_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1330024647767) c4206trl c4206trr (by decide +kernel) c4206trl_closed c4206trr_closed
theorem c4206t_closed : every (GhostNGram.checkLocal c4206M c4206S 2) c4206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78742659) c4206tl c4206tr (by decide +kernel) c4206tl_closed c4206tr_closed
noncomputable def c4206 : VerifiedNonhalting4 := ⟨c4206M,
  GhostNGram.check_neverHalts c4206M c4206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4206t_closed)⟩
noncomputable def c4207M : Machine 4 := unpackMachine4 12291100677
noncomputable def c4207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c43313cf3ff030f0031f3c3f3033c3c3000c0c303cc0ff0
noncomputable def c4207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf00cfcf2ffc830ff0c83cd3f340cd03c430d3337f32
noncomputable def c4207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c4207tl c4207tr
noncomputable def c4207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4207t⟩
theorem c4207tl_closed : every (GhostNGram.checkLocal c4207M c4207S 1) c4207tl.values = true := by
  decide +kernel
theorem c4207tr_closed : every (GhostNGram.checkLocal c4207M c4207S 1) c4207tr.values = true := by
  decide +kernel
theorem c4207t_closed : every (GhostNGram.checkLocal c4207M c4207S 1) c4207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c4207tl c4207tr (by decide +kernel) c4207tl_closed c4207tr_closed
noncomputable def c4207 : VerifiedNonhalting4 := ⟨c4207M,
  GhostNGram.check_neverHalts c4207M c4207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4207t_closed)⟩
noncomputable def c4208M : Machine 4 := unpackMachine4 12291116677
noncomputable def c4208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c30c4f31f3c3ff000c3c30fcc0c3c
noncomputable def c4208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf00cc30f333fcf23f37c32fccbff2
noncomputable def c4208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4208tl c4208tr
noncomputable def c4208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4208t⟩
theorem c4208tl_closed : every (GhostNGram.checkLocal c4208M c4208S 1) c4208tl.values = true := by
  decide +kernel
theorem c4208tr_closed : every (GhostNGram.checkLocal c4208M c4208S 1) c4208tr.values = true := by
  decide +kernel
theorem c4208t_closed : every (GhostNGram.checkLocal c4208M c4208S 1) c4208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4208tl c4208tr (by decide +kernel) c4208tl_closed c4208tr_closed
noncomputable def c4208 : VerifiedNonhalting4 := ⟨c4208M,
  GhostNGram.check_neverHalts c4208M c4208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4208t_closed)⟩
noncomputable def c4209M : Machine 4 := unpackMachine4 12291140677
noncomputable def c4209t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf030cc030f0cff4f0fdfc3f4f032003c7f0310ccc4f0f0000c3f0300c0f3f03d
noncomputable def c4209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c4209t⟩
theorem c4209t_closed : every (GhostNGram.checkLocal c4209M c4209S 2) c4209t.values = true := by
  decide +kernel
noncomputable def c4209 : VerifiedNonhalting4 := ⟨c4209M,
  GhostNGram.check_neverHalts c4209M c4209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4209t_closed)⟩
noncomputable def c4210M : Machine 4 := unpackMachine4 12291156677
noncomputable def c4210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdf0c80f130c4f3133f7ff030f3f3000c3c30f3c0f3c
noncomputable def c4210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf3c3ff0ff33cc0ff03c033f3cbff2003c30f
noncomputable def c4210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c4210tl c4210tr
noncomputable def c4210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4210t⟩
theorem c4210tl_closed : every (GhostNGram.checkLocal c4210M c4210S 1) c4210tl.values = true := by
  decide +kernel
theorem c4210tr_closed : every (GhostNGram.checkLocal c4210M c4210S 1) c4210tr.values = true := by
  decide +kernel
theorem c4210t_closed : every (GhostNGram.checkLocal c4210M c4210S 1) c4210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c4210tl c4210tr (by decide +kernel) c4210tl_closed c4210tr_closed
noncomputable def c4210 : VerifiedNonhalting4 := ⟨c4210M,
  GhostNGram.check_neverHalts c4210M c4210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4210t_closed)⟩
noncomputable def c4211M : Machine 4 := unpackMachine4 12550244677
noncomputable def c4211tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0303c3c33033cc3cf30330c3cc30000c0c030f00c0c330
noncomputable def c4211tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0f0c03cf00f0303cf0fc0cff0333c3ccf030fc3cff0
noncomputable def c4211tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246000) c4211tllll c4211tlllr
noncomputable def c4211tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3cf3cf3c33c3ccf3f33c3f0f3fc3c330f3cc3c0f0f0c33c
noncomputable def c4211tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333f0f0fcfc3f00cfcf03f030fcffcf000fc303f330fc
noncomputable def c4211tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65340) c4211tllrl c4211tllrr
noncomputable def c4211tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258108) c4211tlll c4211tllr
noncomputable def c4211tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cffc3fff0f3fcfcff0cffcff3f0c3fc0f3f33cfc3f3f3c3fc
noncomputable def c4211tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc73cf13f3c7fcf13c3c7f0f1003c430f1cc3c43cf1
noncomputable def c4211tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c4211tlrll c4211tlrlr
noncomputable def c4211tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f032cf0cbfff1cc0c8f0320ffc73ff1ccfc4f3f1fcfc4fff1
noncomputable def c4211tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3cbff32cc3cbf0f2fcccb3f32ff0cb33323ccc8ff32
noncomputable def c4211tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c4211tlrrl c4211tlrrr
noncomputable def c4211tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c4211tlrl c4211tlrr
noncomputable def c4211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249084) c4211tll c4211tlr
noncomputable def c4211trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c0e3f038f00efc0383c0efffc8300eccfcbf3f2cffcb300e
noncomputable def c4211trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc338ff0effc3b30cefcc383f0e0cc3b330e3cc3b3f0e
noncomputable def c4211trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261134) c4211trlll c4211trllr
noncomputable def c4211trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f033030cc3033cc0ccf033cff3bffceff33b33cefcf380033
noncomputable def c4211trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fccff3330fccf3f330cccf3333cf0ccfc33ff0ccf333
noncomputable def c4211trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c4211trlrl c4211trlrr
noncomputable def c4211trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c4211trll c4211trlr
noncomputable def c4211trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc0f0f03ff00f0303ccc0f0c03f300f0003cc00ff003cf00f
noncomputable def c4211trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f330f3cc3ff30f30c3fc30f3f03ffc0f00c3c330f
noncomputable def c4211trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211983) c4211trrll c4211trrlr
noncomputable def c4211trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cccf0f33cf0cffc33ccccff033c30cf3fc3fff0f3033f30cf
noncomputable def c4211trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3ccfcff3f3cffcff0f3cf3cf3f33ffccf30f3ff3cf
noncomputable def c4211trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212175) c4211trrrl c4211trrrr
noncomputable def c4211trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212751) c4211trrl c4211trrr
noncomputable def c4211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261939) c4211trl c4211trr
noncomputable def c4211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c4211tl c4211tr
noncomputable def c4211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 7 3 2 0x3f3f30fc300), c4211t⟩
theorem c4211tllll_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tllll.values = true := by
  decide +kernel
theorem c4211tlllr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tlllr.values = true := by
  decide +kernel
theorem c4211tlll_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246000) c4211tllll c4211tlllr (by decide +kernel) c4211tllll_closed c4211tlllr_closed
theorem c4211tllrl_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tllrl.values = true := by
  decide +kernel
theorem c4211tllrr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tllrr.values = true := by
  decide +kernel
theorem c4211tllr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65340) c4211tllrl c4211tllrr (by decide +kernel) c4211tllrl_closed c4211tllrr_closed
theorem c4211tll_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258108) c4211tlll c4211tllr (by decide +kernel) c4211tlll_closed c4211tllr_closed
theorem c4211tlrll_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tlrll.values = true := by
  decide +kernel
theorem c4211tlrlr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tlrlr.values = true := by
  decide +kernel
theorem c4211tlrl_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c4211tlrll c4211tlrlr (by decide +kernel) c4211tlrll_closed c4211tlrlr_closed
theorem c4211tlrrl_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tlrrl.values = true := by
  decide +kernel
theorem c4211tlrrr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tlrrr.values = true := by
  decide +kernel
theorem c4211tlrr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c4211tlrrl c4211tlrrr (by decide +kernel) c4211tlrrl_closed c4211tlrrr_closed
theorem c4211tlr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c4211tlrl c4211tlrr (by decide +kernel) c4211tlrl_closed c4211tlrr_closed
theorem c4211tl_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249084) c4211tll c4211tlr (by decide +kernel) c4211tll_closed c4211tlr_closed
theorem c4211trlll_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trlll.values = true := by
  decide +kernel
theorem c4211trllr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trllr.values = true := by
  decide +kernel
theorem c4211trll_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261134) c4211trlll c4211trllr (by decide +kernel) c4211trlll_closed c4211trllr_closed
theorem c4211trlrl_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trlrl.values = true := by
  decide +kernel
theorem c4211trlrr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trlrr.values = true := by
  decide +kernel
theorem c4211trlr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c4211trlrl c4211trlrr (by decide +kernel) c4211trlrl_closed c4211trlrr_closed
theorem c4211trl_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c4211trll c4211trlr (by decide +kernel) c4211trll_closed c4211trlr_closed
theorem c4211trrll_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trrll.values = true := by
  decide +kernel
theorem c4211trrlr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trrlr.values = true := by
  decide +kernel
theorem c4211trrl_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211983) c4211trrll c4211trrlr (by decide +kernel) c4211trrll_closed c4211trrlr_closed
theorem c4211trrrl_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trrrl.values = true := by
  decide +kernel
theorem c4211trrrr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trrrr.values = true := by
  decide +kernel
theorem c4211trrr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212175) c4211trrrl c4211trrrr (by decide +kernel) c4211trrrl_closed c4211trrrr_closed
theorem c4211trr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212751) c4211trrl c4211trrr (by decide +kernel) c4211trrl_closed c4211trrr_closed
theorem c4211tr_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261939) c4211trl c4211trr (by decide +kernel) c4211trl_closed c4211trr_closed
theorem c4211t_closed : every (GhostNGram.checkLocal c4211M c4211S 2) c4211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c4211tl c4211tr (by decide +kernel) c4211tl_closed c4211tr_closed
noncomputable def c4211 : VerifiedNonhalting4 := ⟨c4211M,
  GhostNGram.check_neverHalts c4211M c4211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4211t_closed)⟩
noncomputable def c4212M : Machine 4 := unpackMachine4 12566244677
noncomputable def c4212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc80f10fc7c323cf0cfc00c00f030f0ffc
noncomputable def c4212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf00cc30f333fcceffcbc0efc3bfce
noncomputable def c4212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4212tl c4212tr
noncomputable def c4212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4212t⟩
theorem c4212tl_closed : every (GhostNGram.checkLocal c4212M c4212S 1) c4212tl.values = true := by
  decide +kernel
theorem c4212tr_closed : every (GhostNGram.checkLocal c4212M c4212S 1) c4212tr.values = true := by
  decide +kernel
theorem c4212t_closed : every (GhostNGram.checkLocal c4212M c4212S 1) c4212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4212tl c4212tr (by decide +kernel) c4212tl_closed c4212tr_closed
noncomputable def c4212 : VerifiedNonhalting4 := ⟨c4212M,
  GhostNGram.check_neverHalts c4212M c4212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4212t_closed)⟩
noncomputable def c4213M : Machine 4 := unpackMachine4 12572644677
noncomputable def c4213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f32f3c803203c43f1f0c8f3c33f03f000c00f030f0ffc
noncomputable def c4213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf00cc0f30c3ff0ef33bc0e0038c0e3c3bfce
noncomputable def c4213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4213tl c4213tr
noncomputable def c4213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4213t⟩
theorem c4213tl_closed : every (GhostNGram.checkLocal c4213M c4213S 1) c4213tl.values = true := by
  decide +kernel
theorem c4213tr_closed : every (GhostNGram.checkLocal c4213M c4213S 1) c4213tr.values = true := by
  decide +kernel
theorem c4213t_closed : every (GhostNGram.checkLocal c4213M c4213S 1) c4213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4213tl c4213tr (by decide +kernel) c4213tl_closed c4213tr_closed
noncomputable def c4213 : VerifiedNonhalting4 := ⟨c4213M,
  GhostNGram.check_neverHalts c4213M c4213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4213t_closed)⟩
noncomputable def c4214M : Machine 4 := unpackMachine4 12575844677
noncomputable def c4214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c80f10fc7c323cf0cfc00c00f030f0ffc
noncomputable def c4214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cc0f0c3cf0fff38033f03bf0ef33800f
noncomputable def c4214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4214tl c4214tr
noncomputable def c4214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4214t⟩
theorem c4214tl_closed : every (GhostNGram.checkLocal c4214M c4214S 1) c4214tl.values = true := by
  decide +kernel
theorem c4214tr_closed : every (GhostNGram.checkLocal c4214M c4214S 1) c4214tr.values = true := by
  decide +kernel
theorem c4214t_closed : every (GhostNGram.checkLocal c4214M c4214S 1) c4214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4214tl c4214tr (by decide +kernel) c4214tl_closed c4214tr_closed
noncomputable def c4214 : VerifiedNonhalting4 := ⟨c4214M,
  GhostNGram.check_neverHalts c4214M c4214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4214t_closed)⟩
noncomputable def c4215M : Machine 4 := unpackMachine4 12588644677
noncomputable def c4215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff2f0fbf320fc7c32f3c8cfc3ff0c3c00c00f03cf00f1
noncomputable def c4215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf3c3ff0ff33cc0ff03c033f3fbffe003c30f
noncomputable def c4215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c4215tl c4215tr
noncomputable def c4215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4215t⟩
theorem c4215tl_closed : every (GhostNGram.checkLocal c4215M c4215S 1) c4215tl.values = true := by
  decide +kernel
theorem c4215tr_closed : every (GhostNGram.checkLocal c4215M c4215S 1) c4215tr.values = true := by
  decide +kernel
theorem c4215t_closed : every (GhostNGram.checkLocal c4215M c4215S 1) c4215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c4215tl c4215tr (by decide +kernel) c4215tl_closed c4215tr_closed
noncomputable def c4215 : VerifiedNonhalting4 := ⟨c4215M,
  GhostNGram.check_neverHalts c4215M c4215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4215t_closed)⟩
noncomputable def c4216M : Machine 4 := unpackMachine4 12591844677
noncomputable def c4216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfbff2f0fbf320fc7c32f3cbffcf3f0ffc3cf003003c0c3c33f00f1
noncomputable def c4216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3ff0f0c3cf0f333cc0fffcc00ffccfffe00cfc33f3cfc0f
noncomputable def c4216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4216tl c4216tr
noncomputable def c4216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4216t⟩
theorem c4216tl_closed : every (GhostNGram.checkLocal c4216M c4216S 1) c4216tl.values = true := by
  decide +kernel
theorem c4216tr_closed : every (GhostNGram.checkLocal c4216M c4216S 1) c4216tr.values = true := by
  decide +kernel
theorem c4216t_closed : every (GhostNGram.checkLocal c4216M c4216S 1) c4216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4216tl c4216tr (by decide +kernel) c4216tl_closed c4216tr_closed
noncomputable def c4216 : VerifiedNonhalting4 := ⟨c4216M,
  GhostNGram.check_neverHalts c4216M c4216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4216t_closed)⟩
noncomputable def c4217M : Machine 4 := unpackMachine4 12598244677
noncomputable def c4217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc80f10fc7c323cf0cfc00c00f030f0ffc
noncomputable def c4217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf00cc30f333fcfeffcbc3efcfbffe
noncomputable def c4217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4217tl c4217tr
noncomputable def c4217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4217t⟩
theorem c4217tl_closed : every (GhostNGram.checkLocal c4217M c4217S 1) c4217tl.values = true := by
  decide +kernel
theorem c4217tr_closed : every (GhostNGram.checkLocal c4217M c4217S 1) c4217tr.values = true := by
  decide +kernel
theorem c4217t_closed : every (GhostNGram.checkLocal c4217M c4217S 1) c4217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4217tl c4217tr (by decide +kernel) c4217tl_closed c4217tr_closed
noncomputable def c4217 : VerifiedNonhalting4 := ⟨c4217M,
  GhostNGram.check_neverHalts c4217M c4217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4217t_closed)⟩
noncomputable def c4218M : Machine 4 := unpackMachine4 12604644677
noncomputable def c4218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fcbc3203c43f1fcc8f3c33f03f000c00f030f0ffc
noncomputable def c4218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf00cc3f30c3c3fe3ff8cfef0fbf3ef3fbffe
noncomputable def c4218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4218tl c4218tr
noncomputable def c4218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4218t⟩
theorem c4218tl_closed : every (GhostNGram.checkLocal c4218M c4218S 1) c4218tl.values = true := by
  decide +kernel
theorem c4218tr_closed : every (GhostNGram.checkLocal c4218M c4218S 1) c4218tr.values = true := by
  decide +kernel
theorem c4218t_closed : every (GhostNGram.checkLocal c4218M c4218S 1) c4218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4218tl c4218tr (by decide +kernel) c4218tl_closed c4218tr_closed
noncomputable def c4218 : VerifiedNonhalting4 := ⟨c4218M,
  GhostNGram.check_neverHalts c4218M c4218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4218t_closed)⟩
noncomputable def c4219M : Machine 4 := unpackMachine4 12607844677
noncomputable def c4219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc80f10fc7c323cf0cfc00c00f030f0ffc
noncomputable def c4219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf00cc30f333fcfeffcbc3efcfbffe
noncomputable def c4219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4219tl c4219tr
noncomputable def c4219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4219t⟩
theorem c4219tl_closed : every (GhostNGram.checkLocal c4219M c4219S 1) c4219tl.values = true := by
  decide +kernel
theorem c4219tr_closed : every (GhostNGram.checkLocal c4219M c4219S 1) c4219tr.values = true := by
  decide +kernel
theorem c4219t_closed : every (GhostNGram.checkLocal c4219M c4219S 1) c4219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4219tl c4219tr (by decide +kernel) c4219tl_closed c4219tr_closed
noncomputable def c4219 : VerifiedNonhalting4 := ⟨c4219M,
  GhostNGram.check_neverHalts c4219M c4219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4219t_closed)⟩
noncomputable def c4220M : Machine 4 := unpackMachine4 12611044677
noncomputable def c4220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfffc80330c3fc32fcc8f3c00c0c3c03c7cf2
noncomputable def c4220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4220t⟩
theorem c4220t_closed : every (GhostNGram.checkLocal c4220M c4220S 1) c4220t.values = true := by
  decide +kernel
noncomputable def c4220 : VerifiedNonhalting4 := ⟨c4220M,
  GhostNGram.check_neverHalts c4220M c4220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4220t_closed)⟩
noncomputable def c4221M : Machine 4 := unpackMachine4 12675044677
noncomputable def c4221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c3cccf00cc3f2ffc83f303cbc32fcc8f3c00c0c3c03c7cf2
noncomputable def c4221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4221t⟩
theorem c4221t_closed : every (GhostNGram.checkLocal c4221M c4221S 1) c4221t.values = true := by
  decide +kernel
noncomputable def c4221 : VerifiedNonhalting4 := ⟨c4221M,
  GhostNGram.check_neverHalts c4221M c4221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4221t_closed)⟩
noncomputable def c4222M : Machine 4 := unpackMachine4 15939068677
noncomputable def c4222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fff3f33fc33f330fcc33cff032f3c7c0d03c403030f3c3c33c7c32
noncomputable def c4222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4222t⟩
theorem c4222t_closed : every (GhostNGram.checkLocal c4222M c4222S 1) c4222t.values = true := by
  decide +kernel
noncomputable def c4222 : VerifiedNonhalting4 := ⟨c4222M,
  GhostNGram.check_neverHalts c4222M c4222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4222t_closed)⟩
noncomputable def c4223M : Machine 4 := unpackMachine4 15875076677
noncomputable def c4223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc32c00c0ff3037c0d00c0c3c03c4c32
noncomputable def c4223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c4223t⟩
theorem c4223t_closed : every (GhostNGram.checkLocal c4223M c4223S 1) c4223t.values = true := by
  decide +kernel
noncomputable def c4223 : VerifiedNonhalting4 := ⟨c4223M,
  GhostNGram.check_neverHalts c4223M c4223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4223t_closed)⟩
noncomputable def c4224M : Machine 4 := unpackMachine4 16387076677
noncomputable def c4224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc3c4c0df034c3c00c0cf0f3c00f1
noncomputable def c4224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ff0333f37fcdf0c80ff
noncomputable def c4224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c4224tl c4224tr
noncomputable def c4224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4224t⟩
theorem c4224tl_closed : every (GhostNGram.checkLocal c4224M c4224S 1) c4224tl.values = true := by
  decide +kernel
theorem c4224tr_closed : every (GhostNGram.checkLocal c4224M c4224S 1) c4224tr.values = true := by
  decide +kernel
theorem c4224t_closed : every (GhostNGram.checkLocal c4224M c4224S 1) c4224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c4224tl c4224tr (by decide +kernel) c4224tl_closed c4224tr_closed
noncomputable def c4224 : VerifiedNonhalting4 := ⟨c4224M,
  GhostNGram.check_neverHalts c4224M c4224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4224t_closed)⟩
noncomputable def c4225M : Machine 4 := unpackMachine4 16515076677
noncomputable def c4225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc0d3337ccd30c40f100c3c3030f30f1
noncomputable def c4225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff3cb033c0ffcff
noncomputable def c4225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4225tl c4225tr
noncomputable def c4225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4225t⟩
theorem c4225tl_closed : every (GhostNGram.checkLocal c4225M c4225S 1) c4225tl.values = true := by
  decide +kernel
theorem c4225tr_closed : every (GhostNGram.checkLocal c4225M c4225S 1) c4225tr.values = true := by
  decide +kernel
theorem c4225t_closed : every (GhostNGram.checkLocal c4225M c4225S 1) c4225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4225tl c4225tr (by decide +kernel) c4225tl_closed c4225tr_closed
noncomputable def c4225 : VerifiedNonhalting4 := ⟨c4225M,
  GhostNGram.check_neverHalts c4225M c4225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4225t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c4373M : Machine 4 := unpackMachine4 21775980677
noncomputable def c4373tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x76bca0400000032810000f5bca04b1c8000ddc2c7203b77533bc80eddd4cef20003770b1cb5ebdd42c72b7af7533bcadebdd4000ad7ae2f00000000180000a0001230002adeb8bc000a03b62f33bcb5ebdd4
noncomputable def c4373tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xde76d7adf94058b5eb7e58e76d7adf9639dadeb7e5de7676d7324058adeb7e5de76b7adf940589db5cc98e76f5d732779dbd75cc9000a76bd71400035eb795000003b5e54002bd6f5c50162f5d732639d9db5cc9
noncomputable def c4373tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48150421) c4373tll c4373tlr
noncomputable def c4373trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x16276be4ba39dbd6f92ede76f5be4bb79d800038201520000e0a39d80003820162f5be4ba39d8017cf1cef276bd7b40588017cf1cef2f5bd7b639d80ed7e5de7603b5f94b1cbd6f5ed2c7276bd7b779d8017cf1
noncomputable def c4373trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x33bc80076efcee403b6afcb1c80076efcee4d7aeaff3b92debabf2c64d7aeafcb1900edabf000a001da9cb1e0000b9fcef80002e7e39d8007e36de7676be4b80588007e36de76001f8d8b192debabf
noncomputable def c4373tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2447491397934) c4373trl c4373trr
noncomputable def c4373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23757510629) c4373tl c4373tr
noncomputable def c4373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x76bdeb780ed6bd6b7ac0038000), (unpackWindows 7 3 5 0x1bcee39de7792c7202c40028000), c4373t⟩
theorem c4373tll_closed : every (GhostNGram.checkLocal c4373M c4373S 2) c4373tll.values = true := by
  decide +kernel
theorem c4373tlr_closed : every (GhostNGram.checkLocal c4373M c4373S 2) c4373tlr.values = true := by
  decide +kernel
theorem c4373tl_closed : every (GhostNGram.checkLocal c4373M c4373S 2) c4373tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48150421) c4373tll c4373tlr (by decide +kernel) c4373tll_closed c4373tlr_closed
theorem c4373trl_closed : every (GhostNGram.checkLocal c4373M c4373S 2) c4373trl.values = true := by
  decide +kernel
theorem c4373trr_closed : every (GhostNGram.checkLocal c4373M c4373S 2) c4373trr.values = true := by
  decide +kernel
theorem c4373tr_closed : every (GhostNGram.checkLocal c4373M c4373S 2) c4373tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2447491397934) c4373trl c4373trr (by decide +kernel) c4373trl_closed c4373trr_closed
theorem c4373t_closed : every (GhostNGram.checkLocal c4373M c4373S 2) c4373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23757510629) c4373tl c4373tr (by decide +kernel) c4373tl_closed c4373tr_closed
noncomputable def c4373 : VerifiedNonhalting4 := ⟨c4373M,
  GhostNGram.check_neverHalts c4373M c4373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4373t_closed)⟩
noncomputable def c4374M : Machine 4 := unpackMachine4 21807980677
noncomputable def c4374tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fd03ff4f0fd00ff433fd0fff000f1000c0303c0cff00ff1
noncomputable def c4374tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc30fffc3fff3ff3cff8fffe3fff4f0323c3fbf03f
noncomputable def c4374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c4374tl c4374tr
noncomputable def c4374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4374t⟩
theorem c4374tl_closed : every (GhostNGram.checkLocal c4374M c4374S 2) c4374tl.values = true := by
  decide +kernel
theorem c4374tr_closed : every (GhostNGram.checkLocal c4374M c4374S 2) c4374tr.values = true := by
  decide +kernel
theorem c4374t_closed : every (GhostNGram.checkLocal c4374M c4374S 2) c4374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c4374tl c4374tr (by decide +kernel) c4374tl_closed c4374tr_closed
noncomputable def c4374 : VerifiedNonhalting4 := ⟨c4374M,
  GhostNGram.check_neverHalts c4374M c4374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4374t_closed)⟩
noncomputable def c4375M : Machine 4 := unpackMachine4 21891188677
noncomputable def c4375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfff0c83f20f0c0fd00c0c3c03c43fd
noncomputable def c4375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4375t⟩
theorem c4375t_closed : every (GhostNGram.checkLocal c4375M c4375S 1) c4375t.values = true := by
  decide +kernel
noncomputable def c4375 : VerifiedNonhalting4 := ⟨c4375M,
  GhostNGram.check_neverHalts c4375M c4375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4375t_closed)⟩
noncomputable def c4376M : Machine 4 := unpackMachine4 22147188677
noncomputable def c4376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbcf20fc83c3f0c80f10ff4c3c00c03303cf3f32
noncomputable def c4376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4376t⟩
theorem c4376t_closed : every (GhostNGram.checkLocal c4376M c4376S 1) c4376t.values = true := by
  decide +kernel
noncomputable def c4376 : VerifiedNonhalting4 := ⟨c4376M,
  GhostNGram.check_neverHalts c4376M c4376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4376t_closed)⟩
noncomputable def c4377M : Machine 4 := unpackMachine4 22211188677
noncomputable def c4377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c333fc3fdf0c83f230f033100c0cf03fc00f1
noncomputable def c4377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4377t⟩
theorem c4377t_closed : every (GhostNGram.checkLocal c4377M c4377S 1) c4377t.values = true := by
  decide +kernel
noncomputable def c4377 : VerifiedNonhalting4 := ⟨c4377M,
  GhostNGram.check_neverHalts c4377M c4377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4377t_closed)⟩
noncomputable def c4378M : Machine 4 := unpackMachine4 22275188677
noncomputable def c4378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0f0ccffffcbcf20fc80c30cc83fdf0c8f3c00c0c3c03c7f32
noncomputable def c4378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4378t⟩
theorem c4378t_closed : every (GhostNGram.checkLocal c4378M c4378S 1) c4378t.values = true := by
  decide +kernel
noncomputable def c4378 : VerifiedNonhalting4 := ⟨c4378M,
  GhostNGram.check_neverHalts c4378M c4378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4378t_closed)⟩
noncomputable def c4379M : Machine 4 := unpackMachine4 22339188677
noncomputable def c4379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0f0ccff000c3f2ffc8303fcc83fdf0c8f3c00c0c3c03c7cf2
noncomputable def c4379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4379t⟩
theorem c4379t_closed : every (GhostNGram.checkLocal c4379M c4379S 1) c4379t.values = true := by
  decide +kernel
noncomputable def c4379 : VerifiedNonhalting4 := ⟨c4379M,
  GhostNGram.check_neverHalts c4379M c4379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4379t_closed)⟩
noncomputable def c4380M : Machine 4 := unpackMachine4 22659188677
noncomputable def c4380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fc83f333fc3fd00c0c3c03c7c32
noncomputable def c4380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4380t⟩
theorem c4380t_closed : every (GhostNGram.checkLocal c4380M c4380S 1) c4380t.values = true := by
  decide +kernel
noncomputable def c4380 : VerifiedNonhalting4 := ⟨c4380M,
  GhostNGram.check_neverHalts c4380M c4380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4380t_closed)⟩
noncomputable def c4381M : Machine 4 := unpackMachine4 22915188677
noncomputable def c4381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f20fcc3fd00c0c3c03c7c32
noncomputable def c4381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4381t⟩
theorem c4381t_closed : every (GhostNGram.checkLocal c4381M c4381S 1) c4381t.values = true := by
  decide +kernel
noncomputable def c4381 : VerifiedNonhalting4 := ⟨c4381M,
  GhostNGram.check_neverHalts c4381M c4381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4381t_closed)⟩
noncomputable def c4382M : Machine 4 := unpackMachine4 22979188677
noncomputable def c4382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f20fcc3fd00c0c3c03c7c32
noncomputable def c4382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4382t⟩
theorem c4382t_closed : every (GhostNGram.checkLocal c4382M c4382S 1) c4382t.values = true := by
  decide +kernel
noncomputable def c4382 : VerifiedNonhalting4 := ⟨c4382M,
  GhostNGram.check_neverHalts c4382M c4382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4382t_closed)⟩
noncomputable def c4383M : Machine 4 := unpackMachine4 21891196677
noncomputable def c4383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffc320f0c0fd00c0c3c03c43fd
noncomputable def c4383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4383t⟩
theorem c4383t_closed : every (GhostNGram.checkLocal c4383M c4383S 1) c4383t.values = true := by
  decide +kernel
noncomputable def c4383 : VerifiedNonhalting4 := ⟨c4383M,
  GhostNGram.check_neverHalts c4383M c4383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4383t_closed)⟩
noncomputable def c4384M : Machine 4 := unpackMachine4 22147196677
noncomputable def c4384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffff2fccbcf20f0c0f10ff4c3c00c03303cf3c32
noncomputable def c4384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4384t⟩
theorem c4384t_closed : every (GhostNGram.checkLocal c4384M c4384S 1) c4384t.values = true := by
  decide +kernel
noncomputable def c4384 : VerifiedNonhalting4 := ⟨c4384M,
  GhostNGram.check_neverHalts c4384M c4384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4384t_closed)⟩
noncomputable def c4385M : Machine 4 := unpackMachine4 22211196677
noncomputable def c4385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3fdf0c83c330f033100c0cf03fc00f1
noncomputable def c4385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4385t⟩
theorem c4385t_closed : every (GhostNGram.checkLocal c4385M c4385S 1) c4385t.values = true := by
  decide +kernel
noncomputable def c4385 : VerifiedNonhalting4 := ⟨c4385M,
  GhostNGram.check_neverHalts c4385M c4385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4385t_closed)⟩
noncomputable def c4386M : Machine 4 := unpackMachine4 22275196677
noncomputable def c4386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff030fcf2ffc83c30cc83fdf0c8f3c00c0c3c03c7f32
noncomputable def c4386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4386t⟩
theorem c4386t_closed : every (GhostNGram.checkLocal c4386M c4386S 1) c4386t.values = true := by
  decide +kernel
noncomputable def c4386 : VerifiedNonhalting4 := ⟨c4386M,
  GhostNGram.check_neverHalts c4386M c4386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4386t_closed)⟩
noncomputable def c4387M : Machine 4 := unpackMachine4 22339196677
noncomputable def c4387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0c0fff2000c3c3fcc83fdf0c8f3c00c0c3c03c7cf2
noncomputable def c4387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4387t⟩
theorem c4387t_closed : every (GhostNGram.checkLocal c4387M c4387S 1) c4387t.values = true := by
  decide +kernel
noncomputable def c4387 : VerifiedNonhalting4 := ⟨c4387M,
  GhostNGram.check_neverHalts c4387M c4387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4387t_closed)⟩
noncomputable def c4388M : Machine 4 := unpackMachine4 22659196677
noncomputable def c4388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3f333fc3fd00c0c3c03c7c32
noncomputable def c4388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4388t⟩
theorem c4388t_closed : every (GhostNGram.checkLocal c4388M c4388S 1) c4388t.values = true := by
  decide +kernel
noncomputable def c4388 : VerifiedNonhalting4 := ⟨c4388M,
  GhostNGram.check_neverHalts c4388M c4388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4388t_closed)⟩
noncomputable def c4389M : Machine 4 := unpackMachine4 22915196677
noncomputable def c4389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f20fcc3fd00c0c3c03c7c32
noncomputable def c4389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4389t⟩
theorem c4389t_closed : every (GhostNGram.checkLocal c4389M c4389S 1) c4389t.values = true := by
  decide +kernel
noncomputable def c4389 : VerifiedNonhalting4 := ⟨c4389M,
  GhostNGram.check_neverHalts c4389M c4389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4389t_closed)⟩
noncomputable def c4390M : Machine 4 := unpackMachine4 22979196677
noncomputable def c4390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0c83f303c403030f03fd
noncomputable def c4390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4390t⟩
theorem c4390t_closed : every (GhostNGram.checkLocal c4390M c4390S 1) c4390t.values = true := by
  decide +kernel
noncomputable def c4390 : VerifiedNonhalting4 := ⟨c4390M,
  GhostNGram.check_neverHalts c4390M c4390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4390t_closed)⟩
noncomputable def c4391M : Machine 4 := unpackMachine4 23046244677
noncomputable def c4391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c3f00f1c3c7c3c00c303030f00fc
noncomputable def c4391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fffce33ff3cef0c8c0e0f38fce
noncomputable def c4391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c4391tl c4391tr
noncomputable def c4391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4391t⟩
theorem c4391tl_closed : every (GhostNGram.checkLocal c4391M c4391S 1) c4391tl.values = true := by
  decide +kernel
theorem c4391tr_closed : every (GhostNGram.checkLocal c4391M c4391S 1) c4391tr.values = true := by
  decide +kernel
theorem c4391t_closed : every (GhostNGram.checkLocal c4391M c4391S 1) c4391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c4391tl c4391tr (by decide +kernel) c4391tl_closed c4391tr_closed
noncomputable def c4391 : VerifiedNonhalting4 := ⟨c4391M,
  GhostNGram.check_neverHalts c4391M c4391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4391t_closed)⟩
noncomputable def c4392M : Machine 4 := unpackMachine4 23049460677
noncomputable def c4392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0cdf0c83ce00c40f100c0c3030f000d
noncomputable def c4392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4392t⟩
theorem c4392t_closed : every (GhostNGram.checkLocal c4392M c4392S 1) c4392t.values = true := by
  decide +kernel
noncomputable def c4392 : VerifiedNonhalting4 := ⟨c4392M,
  GhostNGram.check_neverHalts c4392M c4392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4392t_closed)⟩
noncomputable def c4393M : Machine 4 := unpackMachine4 23049468677
noncomputable def c4393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc3200383ce00c40f100c0c3030f00cd
noncomputable def c4393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4393t⟩
theorem c4393t_closed : every (GhostNGram.checkLocal c4393M c4393S 1) c4393t.values = true := by
  decide +kernel
noncomputable def c4393 : VerifiedNonhalting4 := ⟨c4393M,
  GhostNGram.check_neverHalts c4393M c4393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4393t_closed)⟩
noncomputable def c4394M : Machine 4 := unpackMachine4 23049492677
noncomputable def c4394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfffffcbf32f3c83ce0f340f10334c3c00c03303cf3c32
noncomputable def c4394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4394t⟩
theorem c4394t_closed : every (GhostNGram.checkLocal c4394M c4394S 1) c4394t.values = true := by
  decide +kernel
noncomputable def c4394 : VerifiedNonhalting4 := ⟨c4394M,
  GhostNGram.check_neverHalts c4394M c4394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4394t_closed)⟩
noncomputable def c4395M : Machine 4 := unpackMachine4 23049500677
noncomputable def c4395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce33fc0cd0f37c3230f033100c0cf03fc00f1
noncomputable def c4395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4395t⟩
theorem c4395t_closed : every (GhostNGram.checkLocal c4395M c4395S 1) c4395t.values = true := by
  decide +kernel
noncomputable def c4395 : VerifiedNonhalting4 := ⟨c4395M,
  GhostNGram.check_neverHalts c4395M c4395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4395t_closed)⟩
noncomputable def c4396M : Machine 4 := unpackMachine4 23049532677
noncomputable def c4396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0c83ce03c403030f00fd
noncomputable def c4396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4396t⟩
theorem c4396t_closed : every (GhostNGram.checkLocal c4396M c4396S 1) c4396t.values = true := by
  decide +kernel
noncomputable def c4396 : VerifiedNonhalting4 := ⟨c4396M,
  GhostNGram.check_neverHalts c4396M c4396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4396t_closed)⟩
noncomputable def c4397M : Machine 4 := unpackMachine4 23049540677
noncomputable def c4397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3c4c3df0f7c3100c3c3030f00f1
noncomputable def c4397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3f3bfce33fc3ce33f7cfdf0cb3ce
noncomputable def c4397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4397tl c4397tr
noncomputable def c4397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4397t⟩
theorem c4397tl_closed : every (GhostNGram.checkLocal c4397M c4397S 1) c4397tl.values = true := by
  decide +kernel
theorem c4397tr_closed : every (GhostNGram.checkLocal c4397M c4397S 1) c4397tr.values = true := by
  decide +kernel
theorem c4397t_closed : every (GhostNGram.checkLocal c4397M c4397S 1) c4397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4397tl c4397tr (by decide +kernel) c4397tl_closed c4397tr_closed
noncomputable def c4397 : VerifiedNonhalting4 := ⟨c4397M,
  GhostNGram.check_neverHalts c4397M c4397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4397t_closed)⟩
noncomputable def c4398M : Machine 4 := unpackMachine4 23049548677
noncomputable def c4398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce33fcc0ec3f7c320f380f1c3c4c3c00c0c30c0c40fd
noncomputable def c4398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4398t⟩
theorem c4398t_closed : every (GhostNGram.checkLocal c4398M c4398S 1) c4398t.values = true := by
  decide +kernel
noncomputable def c4398 : VerifiedNonhalting4 := ⟨c4398M,
  GhostNGram.check_neverHalts c4398M c4398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4398t_closed)⟩
noncomputable def c4399M : Machine 4 := unpackMachine4 23049572677
noncomputable def c4399tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ccfc0ff0ffc3cf000c0c3033c03f0
noncomputable def c4399tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c4ffcf3f03fccff3ffc
noncomputable def c4399tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c4399tll c4399tlr
noncomputable def c4399trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff40fd3fc7ff1c0f70fd
noncomputable def c4399trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3f3bfce33fc3cef038ccef33b3ce
noncomputable def c4399tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4399trl c4399trr
noncomputable def c4399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c4399tl c4399tr
noncomputable def c4399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4399t⟩
theorem c4399tll_closed : every (GhostNGram.checkLocal c4399M c4399S 1) c4399tll.values = true := by
  decide +kernel
theorem c4399tlr_closed : every (GhostNGram.checkLocal c4399M c4399S 1) c4399tlr.values = true := by
  decide +kernel
theorem c4399tl_closed : every (GhostNGram.checkLocal c4399M c4399S 1) c4399tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c4399tll c4399tlr (by decide +kernel) c4399tll_closed c4399tlr_closed
theorem c4399trl_closed : every (GhostNGram.checkLocal c4399M c4399S 1) c4399trl.values = true := by
  decide +kernel
theorem c4399trr_closed : every (GhostNGram.checkLocal c4399M c4399S 1) c4399trr.values = true := by
  decide +kernel
theorem c4399tr_closed : every (GhostNGram.checkLocal c4399M c4399S 1) c4399tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4399trl c4399trr (by decide +kernel) c4399trl_closed c4399trr_closed
theorem c4399t_closed : every (GhostNGram.checkLocal c4399M c4399S 1) c4399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c4399tl c4399tr (by decide +kernel) c4399tl_closed c4399tr_closed
noncomputable def c4399 : VerifiedNonhalting4 := ⟨c4399M,
  GhostNGram.check_neverHalts c4399M c4399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4399t_closed)⟩
noncomputable def c4400M : Machine 4 := unpackMachine4 23049580677
noncomputable def c4400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc40f1c3c43f133f3cfc00c0c3030f3031
noncomputable def c4400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcfceff38cfff0383ce03f70fdf0cb3ce
noncomputable def c4400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4400tl c4400tr
noncomputable def c4400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4400t⟩
theorem c4400tl_closed : every (GhostNGram.checkLocal c4400M c4400S 1) c4400tl.values = true := by
  decide +kernel
theorem c4400tr_closed : every (GhostNGram.checkLocal c4400M c4400S 1) c4400tr.values = true := by
  decide +kernel
theorem c4400t_closed : every (GhostNGram.checkLocal c4400M c4400S 1) c4400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4400tl c4400tr (by decide +kernel) c4400tl_closed c4400tr_closed
noncomputable def c4400 : VerifiedNonhalting4 := ⟨c4400M,
  GhostNGram.check_neverHalts c4400M c4400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4400t_closed)⟩
noncomputable def c4401M : Machine 4 := unpackMachine4 23436644677
noncomputable def c4401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbc320ccbf323cf00f100c033030f0032
noncomputable def c4401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0c30f0ccff0c380ce0fcbff200383ce
noncomputable def c4401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4401tl c4401tr
noncomputable def c4401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4401t⟩
theorem c4401tl_closed : every (GhostNGram.checkLocal c4401M c4401S 1) c4401tl.values = true := by
  decide +kernel
theorem c4401tr_closed : every (GhostNGram.checkLocal c4401M c4401S 1) c4401tr.values = true := by
  decide +kernel
theorem c4401t_closed : every (GhostNGram.checkLocal c4401M c4401S 1) c4401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4401tl c4401tr (by decide +kernel) c4401tl_closed c4401tr_closed
noncomputable def c4401 : VerifiedNonhalting4 := ⟨c4401M,
  GhostNGram.check_neverHalts c4401M c4401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4401t_closed)⟩
noncomputable def c4402M : Machine 4 := unpackMachine4 23439844677
noncomputable def c4402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc3c3ffc83ce03ffcf2f0cbf323cf00300cc0c3c03c43f2
noncomputable def c4402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4402t⟩
theorem c4402t_closed : every (GhostNGram.checkLocal c4402M c4402S 1) c4402t.values = true := by
  decide +kernel
noncomputable def c4402 : VerifiedNonhalting4 := ⟨c4402M,
  GhostNGram.check_neverHalts c4402M c4402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4402t_closed)⟩
noncomputable def c4403M : Machine 4 := unpackMachine4 23759844677
noncomputable def c4403tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0ce00f380ff200fc8f3f23ffc800f13c0c833fc000c0303c0fff0f0f2
noncomputable def c4403tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfff0fffc33ff00fffc3ff03ffc00fff03fc0ff303f38ffcef00fc30ff
noncomputable def c4403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c4403tl c4403tr
noncomputable def c4403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4403t⟩
theorem c4403tl_closed : every (GhostNGram.checkLocal c4403M c4403S 2) c4403tl.values = true := by
  decide +kernel
theorem c4403tr_closed : every (GhostNGram.checkLocal c4403M c4403S 2) c4403tr.values = true := by
  decide +kernel
theorem c4403t_closed : every (GhostNGram.checkLocal c4403M c4403S 2) c4403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c4403tl c4403tr (by decide +kernel) c4403tl_closed c4403tr_closed
noncomputable def c4403 : VerifiedNonhalting4 := ⟨c4403M,
  GhostNGram.check_neverHalts c4403M c4403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4403t_closed)⟩
noncomputable def c4404M : Machine 4 := unpackMachine4 24079844677
noncomputable def c4404tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc8f0ce3cfc8f0f200fc80ff203fc43ffc003c4303c000c00ff00cff0f032
noncomputable def c4404tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3ffc3fff0cffc03fff0ffc0ffff03ffc03f003fcffce3cf380fce03fcc30ff
noncomputable def c4404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c4404tl c4404tr
noncomputable def c4404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4404t⟩
theorem c4404tl_closed : every (GhostNGram.checkLocal c4404M c4404S 2) c4404tl.values = true := by
  decide +kernel
theorem c4404tr_closed : every (GhostNGram.checkLocal c4404M c4404S 2) c4404tr.values = true := by
  decide +kernel
theorem c4404t_closed : every (GhostNGram.checkLocal c4404M c4404S 2) c4404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c4404tl c4404tr (by decide +kernel) c4404tl_closed c4404tr_closed
noncomputable def c4404 : VerifiedNonhalting4 := ⟨c4404M,
  GhostNGram.check_neverHalts c4404M c4404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4404t_closed)⟩
noncomputable def c4405M : Machine 4 := unpackMachine4 24143844677
noncomputable def c4405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff20fc8ff233c83f1f0cbcf233c4ffc03c7c3c00c0c3c33f3cf1
noncomputable def c4405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3ffc0ff0330fccfcef3383ceff380ff
noncomputable def c4405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4405tl c4405tr
noncomputable def c4405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4405t⟩
theorem c4405tl_closed : every (GhostNGram.checkLocal c4405M c4405S 1) c4405tl.values = true := by
  decide +kernel
theorem c4405tr_closed : every (GhostNGram.checkLocal c4405M c4405S 1) c4405tr.values = true := by
  decide +kernel
theorem c4405t_closed : every (GhostNGram.checkLocal c4405M c4405S 1) c4405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4405tl c4405tr (by decide +kernel) c4405tl_closed c4405tr_closed
noncomputable def c4405 : VerifiedNonhalting4 := ⟨c4405M,
  GhostNGram.check_neverHalts c4405M c4405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4405t_closed)⟩
noncomputable def c4406M : Machine 4 := unpackMachine4 23062244677
noncomputable def c4406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3cbff20f380f1f0c8c3c00c03303cf3f32
noncomputable def c4406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4406t⟩
theorem c4406t_closed : every (GhostNGram.checkLocal c4406M c4406S 1) c4406t.values = true := by
  decide +kernel
noncomputable def c4406 : VerifiedNonhalting4 := ⟨c4406M,
  GhostNGram.check_neverHalts c4406M c4406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4406t_closed)⟩
noncomputable def c4407M : Machine 4 := unpackMachine4 23065452677
noncomputable def c4407tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f33f03fc0c3cc3c0cf000c303003c03f0
noncomputable def c4407tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf10cc40f133c4ffc33f3cfc0ff3ffc
noncomputable def c4407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c4407tll c4407tlr
noncomputable def c4407trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0c34f0dfc34c0d3fc7ff10037c0d
noncomputable def c4407trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3f3bfce33ffcce303bc0e33383ce
noncomputable def c4407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4407trl c4407trr
noncomputable def c4407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4407tl c4407tr
noncomputable def c4407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4407t⟩
theorem c4407tll_closed : every (GhostNGram.checkLocal c4407M c4407S 1) c4407tll.values = true := by
  decide +kernel
theorem c4407tlr_closed : every (GhostNGram.checkLocal c4407M c4407S 1) c4407tlr.values = true := by
  decide +kernel
theorem c4407tl_closed : every (GhostNGram.checkLocal c4407M c4407S 1) c4407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c4407tll c4407tlr (by decide +kernel) c4407tll_closed c4407tlr_closed
theorem c4407trl_closed : every (GhostNGram.checkLocal c4407M c4407S 1) c4407trl.values = true := by
  decide +kernel
theorem c4407trr_closed : every (GhostNGram.checkLocal c4407M c4407S 1) c4407trr.values = true := by
  decide +kernel
theorem c4407tr_closed : every (GhostNGram.checkLocal c4407M c4407S 1) c4407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4407trl c4407trr (by decide +kernel) c4407trl_closed c4407trr_closed
theorem c4407t_closed : every (GhostNGram.checkLocal c4407M c4407S 1) c4407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4407tl c4407tr (by decide +kernel) c4407tl_closed c4407tr_closed
noncomputable def c4407 : VerifiedNonhalting4 := ⟨c4407M,
  GhostNGram.check_neverHalts c4407M c4407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4407t_closed)⟩
noncomputable def c4408M : Machine 4 := unpackMachine4 23065460677
noncomputable def c4408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38cff0f3400d0337c320cc4c3c00c4cf000c0c303fc00f1
noncomputable def c4408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4408t⟩
theorem c4408t_closed : every (GhostNGram.checkLocal c4408M c4408S 1) c4408t.values = true := by
  decide +kernel
noncomputable def c4408 : VerifiedNonhalting4 := ⟨c4408M,
  GhostNGram.check_neverHalts c4408M c4408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4408t_closed)⟩
noncomputable def c4409M : Machine 4 := unpackMachine4 23065468677
noncomputable def c4409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce33fc3cdf0c80ce30f033100c0cf03fc00f1
noncomputable def c4409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4409t⟩
theorem c4409t_closed : every (GhostNGram.checkLocal c4409M c4409S 1) c4409t.values = true := by
  decide +kernel
noncomputable def c4409 : VerifiedNonhalting4 := ⟨c4409M,
  GhostNGram.check_neverHalts c4409M c4409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4409t_closed)⟩
noncomputable def c4410M : Machine 4 := unpackMachine4 23065492677
noncomputable def c4410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3ce33ffcf2f0cbf32ffc80f13cf03313fc00300cc0cf030f03cd
noncomputable def c4410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4410t⟩
theorem c4410t_closed : every (GhostNGram.checkLocal c4410M c4410S 1) c4410t.values = true := by
  decide +kernel
noncomputable def c4410 : VerifiedNonhalting4 := ⟨c4410M,
  GhostNGram.check_neverHalts c4410M c4410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4410t_closed)⟩
noncomputable def c4411M : Machine 4 := unpackMachine4 23065500677
noncomputable def c4411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3cdf0c83ce30f033100c0cf03fc00f1
noncomputable def c4411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4411t⟩
theorem c4411t_closed : every (GhostNGram.checkLocal c4411M c4411S 1) c4411t.values = true := by
  decide +kernel
noncomputable def c4411 : VerifiedNonhalting4 := ⟨c4411M,
  GhostNGram.check_neverHalts c4411M c4411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4411t_closed)⟩
noncomputable def c4412M : Machine 4 := unpackMachine4 23065532677
noncomputable def c4412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f40f130f7ffcf3f0ffc0cc7c3cffc0c3cf3c0030f0c0cf03fc0cfc
noncomputable def c4412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffff38cff0f3bc0ef338fcefff43fd3ff4cfd3cf7f3df3f7c32
noncomputable def c4412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c4412tl c4412tr
noncomputable def c4412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4412t⟩
theorem c4412tl_closed : every (GhostNGram.checkLocal c4412M c4412S 1) c4412tl.values = true := by
  decide +kernel
theorem c4412tr_closed : every (GhostNGram.checkLocal c4412M c4412S 1) c4412tr.values = true := by
  decide +kernel
theorem c4412t_closed : every (GhostNGram.checkLocal c4412M c4412S 1) c4412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c4412tl c4412tr (by decide +kernel) c4412tl_closed c4412tr_closed
noncomputable def c4412 : VerifiedNonhalting4 := ⟨c4412M,
  GhostNGram.check_neverHalts c4412M c4412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4412t_closed)⟩
noncomputable def c4413M : Machine 4 := unpackMachine4 23065540677
noncomputable def c4413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f4ff1ffc4cf10cc40f1f3c7ffcf0f3cfc3fc0030f0c0cf030f3c31
noncomputable def c4413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fffce33fc3cef03bcce3f3bffd0ff4ffd33f433d3cf7f3df3f7c32
noncomputable def c4413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c4413tl c4413tr
noncomputable def c4413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4413t⟩
theorem c4413tl_closed : every (GhostNGram.checkLocal c4413M c4413S 1) c4413tl.values = true := by
  decide +kernel
theorem c4413tr_closed : every (GhostNGram.checkLocal c4413M c4413S 1) c4413tr.values = true := by
  decide +kernel
theorem c4413t_closed : every (GhostNGram.checkLocal c4413M c4413S 1) c4413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c4413tl c4413tr (by decide +kernel) c4413tl_closed c4413tr_closed
noncomputable def c4413 : VerifiedNonhalting4 := ⟨c4413M,
  GhostNGram.check_neverHalts c4413M c4413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4413t_closed)⟩
noncomputable def c4414M : Machine 4 := unpackMachine4 23065556677
noncomputable def c4414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fdf0c83ce30f033100c0cf03fc00f1
noncomputable def c4414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4414t⟩
theorem c4414t_closed : every (GhostNGram.checkLocal c4414M c4414S 1) c4414t.values = true := by
  decide +kernel
noncomputable def c4414 : VerifiedNonhalting4 := ⟨c4414M,
  GhostNGram.check_neverHalts c4414M c4414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4414t_closed)⟩
noncomputable def c4415M : Machine 4 := unpackMachine4 23065572677
noncomputable def c4415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3d0fc403d0cc4cfc3ff00f13cf0ff030f0cf000c00f00fc00fc
noncomputable def c4415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0f3bf0ef33bfcef03bff2303bf320ff7c32f3c8f0e
noncomputable def c4415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c4415tl c4415tr
noncomputable def c4415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4415t⟩
theorem c4415tl_closed : every (GhostNGram.checkLocal c4415M c4415S 1) c4415tl.values = true := by
  decide +kernel
theorem c4415tr_closed : every (GhostNGram.checkLocal c4415M c4415S 1) c4415tr.values = true := by
  decide +kernel
theorem c4415t_closed : every (GhostNGram.checkLocal c4415M c4415S 1) c4415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c4415tl c4415tr (by decide +kernel) c4415tl_closed c4415tr_closed
noncomputable def c4415 : VerifiedNonhalting4 := ⟨c4415M,
  GhostNGram.check_neverHalts c4415M c4415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4415t_closed)⟩
noncomputable def c4416M : Machine 4 := unpackMachine4 23065580677
noncomputable def c4416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4f3d0cc40f10fc4f3c33f0ff000c0cf030f0ffc
noncomputable def c4416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcffff3383ceff3bff2f03bf320ff7c32f3cbf0e
noncomputable def c4416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4416tl c4416tr
noncomputable def c4416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4416t⟩
theorem c4416tl_closed : every (GhostNGram.checkLocal c4416M c4416S 1) c4416tl.values = true := by
  decide +kernel
theorem c4416tr_closed : every (GhostNGram.checkLocal c4416M c4416S 1) c4416tr.values = true := by
  decide +kernel
theorem c4416t_closed : every (GhostNGram.checkLocal c4416M c4416S 1) c4416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4416tl c4416tr (by decide +kernel) c4416tl_closed c4416tr_closed
noncomputable def c4416 : VerifiedNonhalting4 := ⟨c4416M,
  GhostNGram.check_neverHalts c4416M c4416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4416t_closed)⟩
noncomputable def c4417M : Machine 4 := unpackMachine4 23452644677
noncomputable def c4417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0f3bcf2ffc80c30cc80f1f0c8c3c00c03303cf3f32
noncomputable def c4417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4417t⟩
theorem c4417t_closed : every (GhostNGram.checkLocal c4417M c4417S 1) c4417t.values = true := by
  decide +kernel
noncomputable def c4417 : VerifiedNonhalting4 := ⟨c4417M,
  GhostNGram.check_neverHalts c4417M c4417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4417t_closed)⟩
noncomputable def c4418M : Machine 4 := unpackMachine4 24092644677
noncomputable def c4418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccbf320fc4032f0c8cfc3ff0c3c00c03f03cf00f1
noncomputable def c4418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0f3bfce03ccf0efc38c0effc800ef03bcce
noncomputable def c4418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4418tl c4418tr
noncomputable def c4418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4418t⟩
theorem c4418tl_closed : every (GhostNGram.checkLocal c4418M c4418S 1) c4418tl.values = true := by
  decide +kernel
theorem c4418tr_closed : every (GhostNGram.checkLocal c4418M c4418S 1) c4418tr.values = true := by
  decide +kernel
theorem c4418t_closed : every (GhostNGram.checkLocal c4418M c4418S 1) c4418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4418tl c4418tr (by decide +kernel) c4418tl_closed c4418tr_closed
noncomputable def c4418 : VerifiedNonhalting4 := ⟨c4418M,
  GhostNGram.check_neverHalts c4418M c4418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4418t_closed)⟩
noncomputable def c4419M : Machine 4 := unpackMachine4 24156644677
noncomputable def c4419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf200cbc320cc8ffc03c4f3c00c0c3c33f03f1
noncomputable def c4419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3ceff380f33c3bf0e0038c0ef03bcce
noncomputable def c4419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4419tl c4419tr
noncomputable def c4419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4419t⟩
theorem c4419tl_closed : every (GhostNGram.checkLocal c4419M c4419S 1) c4419tl.values = true := by
  decide +kernel
theorem c4419tr_closed : every (GhostNGram.checkLocal c4419M c4419S 1) c4419tr.values = true := by
  decide +kernel
theorem c4419t_closed : every (GhostNGram.checkLocal c4419M c4419S 1) c4419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4419tl c4419tr (by decide +kernel) c4419tl_closed c4419tr_closed
noncomputable def c4419 : VerifiedNonhalting4 := ⟨c4419M,
  GhostNGram.check_neverHalts c4419M c4419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4419t_closed)⟩
noncomputable def c4420M : Machine 4 := unpackMachine4 23199844677
noncomputable def c4420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf2ffc83f1f0cbf3233f0ffc00c0c3c3cf00f1
noncomputable def c4420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff0f3bfcefc380cef338303
noncomputable def c4420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4420tl c4420tr
noncomputable def c4420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4420t⟩
theorem c4420tl_closed : every (GhostNGram.checkLocal c4420M c4420S 1) c4420tl.values = true := by
  decide +kernel
theorem c4420tr_closed : every (GhostNGram.checkLocal c4420M c4420S 1) c4420tr.values = true := by
  decide +kernel
theorem c4420t_closed : every (GhostNGram.checkLocal c4420M c4420S 1) c4420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4420tl c4420tr (by decide +kernel) c4420tl_closed c4420tr_closed
noncomputable def c4420 : VerifiedNonhalting4 := ⟨c4420M,
  GhostNGram.check_neverHalts c4420M c4420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4420t_closed)⟩
noncomputable def c4421M : Machine 4 := unpackMachine4 23455844677
noncomputable def c4421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfffffc83ce0c0fc32fcc8f3c00c0c3c03c7cf2
noncomputable def c4421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4421t⟩
theorem c4421t_closed : every (GhostNGram.checkLocal c4421M c4421S 1) c4421t.values = true := by
  decide +kernel
noncomputable def c4421 : VerifiedNonhalting4 := ⟨c4421M,
  GhostNGram.check_neverHalts c4421M c4421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4421t_closed)⟩
noncomputable def c4422M : Machine 4 := unpackMachine4 24095844677
noncomputable def c4422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c80f10fc7c323cf0cfc00c00f030f0ffc
noncomputable def c4422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc33330fcf3ff3383cef03bf0e033bfce
noncomputable def c4422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4422tl c4422tr
noncomputable def c4422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4422t⟩
theorem c4422tl_closed : every (GhostNGram.checkLocal c4422M c4422S 1) c4422tl.values = true := by
  decide +kernel
theorem c4422tr_closed : every (GhostNGram.checkLocal c4422M c4422S 1) c4422tr.values = true := by
  decide +kernel
theorem c4422t_closed : every (GhostNGram.checkLocal c4422M c4422S 1) c4422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4422tl c4422tr (by decide +kernel) c4422tl_closed c4422tr_closed
noncomputable def c4422 : VerifiedNonhalting4 := ⟨c4422M,
  GhostNGram.check_neverHalts c4422M c4422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4422t_closed)⟩
noncomputable def c4423M : Machine 4 := unpackMachine4 24159844677
noncomputable def c4423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfffffc83ce0ccfc32fcc8f3c00c0c3c03c7cf2
noncomputable def c4423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4423t⟩
theorem c4423t_closed : every (GhostNGram.checkLocal c4423M c4423S 1) c4423t.values = true := by
  decide +kernel
noncomputable def c4423 : VerifiedNonhalting4 := ⟨c4423M,
  GhostNGram.check_neverHalts c4423M c4423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4423t_closed)⟩
noncomputable def c4424M : Machine 4 := unpackMachine4 23078252677
noncomputable def c4424tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cff0f0fcfc3f033fc0c0f3f03c000c3f030f00f030fc
noncomputable def c4424tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f032fc33730323c0c800f10fff0fffcffff0f0cd
noncomputable def c4424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c4424tll c4424tlr
noncomputable def c4424trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff833fe3cffbf3fe3c3fbf0fefcfc8f03efc0f803fe
noncomputable def c4424trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fffffc3fc3fff3fffc30ff3fffbfffef03fcf0ff
noncomputable def c4424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c4424trl c4424trr
noncomputable def c4424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c4424tl c4424tr
noncomputable def c4424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c4424t⟩
theorem c4424tll_closed : every (GhostNGram.checkLocal c4424M c4424S 2) c4424tll.values = true := by
  decide +kernel
theorem c4424tlr_closed : every (GhostNGram.checkLocal c4424M c4424S 2) c4424tlr.values = true := by
  decide +kernel
theorem c4424tl_closed : every (GhostNGram.checkLocal c4424M c4424S 2) c4424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c4424tll c4424tlr (by decide +kernel) c4424tll_closed c4424tlr_closed
theorem c4424trl_closed : every (GhostNGram.checkLocal c4424M c4424S 2) c4424trl.values = true := by
  decide +kernel
theorem c4424trr_closed : every (GhostNGram.checkLocal c4424M c4424S 2) c4424trr.values = true := by
  decide +kernel
theorem c4424tr_closed : every (GhostNGram.checkLocal c4424M c4424S 2) c4424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c4424trl c4424trr (by decide +kernel) c4424trl_closed c4424trr_closed
theorem c4424t_closed : every (GhostNGram.checkLocal c4424M c4424S 2) c4424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c4424tl c4424tr (by decide +kernel) c4424tl_closed c4424tr_closed
noncomputable def c4424 : VerifiedNonhalting4 := ⟨c4424M,
  GhostNGram.check_neverHalts c4424M c4424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4424t_closed)⟩
noncomputable def c4425M : Machine 4 := unpackMachine4 23078260677
noncomputable def c4425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc03403103c70f130f0cfc00c0c30f0c3cfc
noncomputable def c4425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff3fe3ffbffef0cbc3ec334ccdf3343fe
noncomputable def c4425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4425tl c4425tr
noncomputable def c4425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4425t⟩
theorem c4425tl_closed : every (GhostNGram.checkLocal c4425M c4425S 1) c4425tl.values = true := by
  decide +kernel
theorem c4425tr_closed : every (GhostNGram.checkLocal c4425M c4425S 1) c4425tr.values = true := by
  decide +kernel
theorem c4425t_closed : every (GhostNGram.checkLocal c4425M c4425S 1) c4425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4425tl c4425tr (by decide +kernel) c4425tl_closed c4425tr_closed
noncomputable def c4425 : VerifiedNonhalting4 := ⟨c4425M,
  GhostNGram.check_neverHalts c4425M c4425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4425t_closed)⟩
noncomputable def c4426M : Machine 4 := unpackMachine4 23078268677
noncomputable def c4426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd33340f1c3c40cd30f0cfc00c0c30f0c3cfc
noncomputable def c4426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcffefff8cfff0f83fef0c803ec0fb3fe
noncomputable def c4426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4426tl c4426tr
noncomputable def c4426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4426t⟩
theorem c4426tl_closed : every (GhostNGram.checkLocal c4426M c4426S 1) c4426tl.values = true := by
  decide +kernel
theorem c4426tr_closed : every (GhostNGram.checkLocal c4426M c4426S 1) c4426tr.values = true := by
  decide +kernel
theorem c4426t_closed : every (GhostNGram.checkLocal c4426M c4426S 1) c4426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4426tl c4426tr (by decide +kernel) c4426tl_closed c4426tr_closed
noncomputable def c4426 : VerifiedNonhalting4 := ⟨c4426M,
  GhostNGram.check_neverHalts c4426M c4426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4426t_closed)⟩
noncomputable def c4427M : Machine 4 := unpackMachine4 23078276677
noncomputable def c4427tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fc3c3f3f0fc0cff3f03c000c3f0300c0f030fc
noncomputable def c4427tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f8f0f2fc3c8f032003c4f0cdfc337f032
noncomputable def c4427tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c4427tll c4427tlr
noncomputable def c4427trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffbf3fe03ff833fe3c3fbf0fe00ff8f3fe
noncomputable def c4427trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcffc33ff3cffcf0ffffffbc03f0c3fff0ff
noncomputable def c4427tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65534) c4427trl c4427trr
noncomputable def c4427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c4427tl c4427tr
noncomputable def c4427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4427t⟩
theorem c4427tll_closed : every (GhostNGram.checkLocal c4427M c4427S 2) c4427tll.values = true := by
  decide +kernel
theorem c4427tlr_closed : every (GhostNGram.checkLocal c4427M c4427S 2) c4427tlr.values = true := by
  decide +kernel
theorem c4427tl_closed : every (GhostNGram.checkLocal c4427M c4427S 2) c4427tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c4427tll c4427tlr (by decide +kernel) c4427tll_closed c4427tlr_closed
theorem c4427trl_closed : every (GhostNGram.checkLocal c4427M c4427S 2) c4427trl.values = true := by
  decide +kernel
theorem c4427trr_closed : every (GhostNGram.checkLocal c4427M c4427S 2) c4427trr.values = true := by
  decide +kernel
theorem c4427tr_closed : every (GhostNGram.checkLocal c4427M c4427S 2) c4427tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65534) c4427trl c4427trr (by decide +kernel) c4427trl_closed c4427trr_closed
theorem c4427t_closed : every (GhostNGram.checkLocal c4427M c4427S 2) c4427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c4427tl c4427tr (by decide +kernel) c4427tl_closed c4427tr_closed
noncomputable def c4427 : VerifiedNonhalting4 := ⟨c4427M,
  GhostNGram.check_neverHalts c4427M c4427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4427t_closed)⟩
noncomputable def c4428M : Machine 4 := unpackMachine4 23078292677
noncomputable def c4428tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fc3ccf3f33c0c3f3f03c000c3f0300c0f0333c
noncomputable def c4428tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f2fc334f032fc0c800f10cff0f3fcfcff0f0cd
noncomputable def c4428tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258300) c4428tll c4428tlr
noncomputable def c4428trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffe0cff8f3fefcffbf0fe3c0fbf03e3c3f803fe
noncomputable def c4428trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcffc33ff3cffcf0ff3fffbfffe0c3fff0ff
noncomputable def c4428tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c4428trl c4428trr
noncomputable def c4428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c4428tl c4428tr
noncomputable def c4428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4428t⟩
theorem c4428tll_closed : every (GhostNGram.checkLocal c4428M c4428S 2) c4428tll.values = true := by
  decide +kernel
theorem c4428tlr_closed : every (GhostNGram.checkLocal c4428M c4428S 2) c4428tlr.values = true := by
  decide +kernel
theorem c4428tl_closed : every (GhostNGram.checkLocal c4428M c4428S 2) c4428tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258300) c4428tll c4428tlr (by decide +kernel) c4428tll_closed c4428tlr_closed
theorem c4428trl_closed : every (GhostNGram.checkLocal c4428M c4428S 2) c4428trl.values = true := by
  decide +kernel
theorem c4428trr_closed : every (GhostNGram.checkLocal c4428M c4428S 2) c4428trr.values = true := by
  decide +kernel
theorem c4428tr_closed : every (GhostNGram.checkLocal c4428M c4428S 2) c4428tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c4428trl c4428trr (by decide +kernel) c4428trl_closed c4428trr_closed
theorem c4428t_closed : every (GhostNGram.checkLocal c4428M c4428S 2) c4428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c4428tl c4428tr (by decide +kernel) c4428tl_closed c4428tr_closed
noncomputable def c4428 : VerifiedNonhalting4 := ⟨c4428M,
  GhostNGram.check_neverHalts c4428M c4428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4428t_closed)⟩
noncomputable def c4429M : Machine 4 := unpackMachine4 23078300677
noncomputable def c4429tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c4429tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df03433103c400d3ff3ffcfcf0cfcf3f0031
noncomputable def c4429tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c4429tll c4429tlr
noncomputable def c4429trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c8fcdff37c323337ccd3c37f0d03343cd
noncomputable def c4429trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0ff8ffef0fbf3ef3fbffe
noncomputable def c4429tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4429trl c4429trr
noncomputable def c4429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c4429tl c4429tr
noncomputable def c4429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4429t⟩
theorem c4429tll_closed : every (GhostNGram.checkLocal c4429M c4429S 1) c4429tll.values = true := by
  decide +kernel
theorem c4429tlr_closed : every (GhostNGram.checkLocal c4429M c4429S 1) c4429tlr.values = true := by
  decide +kernel
theorem c4429tl_closed : every (GhostNGram.checkLocal c4429M c4429S 1) c4429tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c4429tll c4429tlr (by decide +kernel) c4429tll_closed c4429tlr_closed
theorem c4429trl_closed : every (GhostNGram.checkLocal c4429M c4429S 1) c4429trl.values = true := by
  decide +kernel
theorem c4429trr_closed : every (GhostNGram.checkLocal c4429M c4429S 1) c4429trr.values = true := by
  decide +kernel
theorem c4429tr_closed : every (GhostNGram.checkLocal c4429M c4429S 1) c4429tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4429trl c4429trr (by decide +kernel) c4429trl_closed c4429trr_closed
theorem c4429t_closed : every (GhostNGram.checkLocal c4429M c4429S 1) c4429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c4429tl c4429tr (by decide +kernel) c4429tl_closed c4429tr_closed
noncomputable def c4429 : VerifiedNonhalting4 := ⟨c4429M,
  GhostNGram.check_neverHalts c4429M c4429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4429t_closed)⟩
noncomputable def c4430M : Machine 4 := unpackMachine4 23078316677
noncomputable def c4430tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fc0cff3f33c0c3f0f0fcfc0f0333c000c3f0300c0f0f33c
noncomputable def c4430tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f8f0f2fc3c8f03efc334f032fcff000f13c337f032
noncomputable def c4430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c4430tll c4430tlr
noncomputable def c4430trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffe0fff833fe3cffbf3fe3f3fbfcfefc3f80cfe0f3f803fe
noncomputable def c4430trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffff0ff0cffcf3fffccfc30ffffff8333f3ccfcf0ff
noncomputable def c4430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65534) c4430trl c4430trr
noncomputable def c4430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c4430tl c4430tr
noncomputable def c4430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c4430t⟩
theorem c4430tll_closed : every (GhostNGram.checkLocal c4430M c4430S 2) c4430tll.values = true := by
  decide +kernel
theorem c4430tlr_closed : every (GhostNGram.checkLocal c4430M c4430S 2) c4430tlr.values = true := by
  decide +kernel
theorem c4430tl_closed : every (GhostNGram.checkLocal c4430M c4430S 2) c4430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c4430tll c4430tlr (by decide +kernel) c4430tll_closed c4430tlr_closed
theorem c4430trl_closed : every (GhostNGram.checkLocal c4430M c4430S 2) c4430trl.values = true := by
  decide +kernel
theorem c4430trr_closed : every (GhostNGram.checkLocal c4430M c4430S 2) c4430trr.values = true := by
  decide +kernel
theorem c4430tr_closed : every (GhostNGram.checkLocal c4430M c4430S 2) c4430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65534) c4430trl c4430trr (by decide +kernel) c4430trl_closed c4430trr_closed
theorem c4430t_closed : every (GhostNGram.checkLocal c4430M c4430S 2) c4430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c4430tl c4430tr (by decide +kernel) c4430tl_closed c4430tr_closed
noncomputable def c4430 : VerifiedNonhalting4 := ⟨c4430M,
  GhostNGram.check_neverHalts c4430M c4430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4430t_closed)⟩
noncomputable def c4431M : Machine 4 := unpackMachine4 23078332677
noncomputable def c4431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33fc3fef0cbc3e3ff8cfdf3f00f1f0f0030f0c0c3c33f3cfd
noncomputable def c4431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4431t⟩
theorem c4431t_closed : every (GhostNGram.checkLocal c4431M c4431S 1) c4431t.values = true := by
  decide +kernel
noncomputable def c4431 : VerifiedNonhalting4 := ⟨c4431M,
  GhostNGram.check_neverHalts c4431M c4431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4431t_closed)⟩
noncomputable def c4432M : Machine 4 := unpackMachine4 23078340677
noncomputable def c4432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c4cfc00c3c3030f3cfc
noncomputable def c4432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33fc3fef3f7c32f0f8ffe
noncomputable def c4432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4432tl c4432tr
noncomputable def c4432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4432t⟩
theorem c4432tl_closed : every (GhostNGram.checkLocal c4432M c4432S 1) c4432tl.values = true := by
  decide +kernel
theorem c4432tr_closed : every (GhostNGram.checkLocal c4432M c4432S 1) c4432tr.values = true := by
  decide +kernel
theorem c4432t_closed : every (GhostNGram.checkLocal c4432M c4432S 1) c4432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4432tl c4432tr (by decide +kernel) c4432tl_closed c4432tr_closed
noncomputable def c4432 : VerifiedNonhalting4 := ⟨c4432M,
  GhostNGram.check_neverHalts c4432M c4432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4432t_closed)⟩
noncomputable def c4433M : Machine 4 := unpackMachine4 23078348677
noncomputable def c4433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ffbc32f0f8ffe33f7cfc03c4c3c00c3c3033f3cfd
noncomputable def c4433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4433t⟩
theorem c4433t_closed : every (GhostNGram.checkLocal c4433M c4433S 1) c4433t.values = true := by
  decide +kernel
noncomputable def c4433 : VerifiedNonhalting4 := ⟨c4433M,
  GhostNGram.check_neverHalts c4433M c4433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4433t_closed)⟩
noncomputable def c4434M : Machine 4 := unpackMachine4 23078356677
noncomputable def c4434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf3f00f133f7c3c00c3c3030f0cfc
noncomputable def c4434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffffbc3f33fc3fef0f8cfef3f8ffe
noncomputable def c4434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4434tl c4434tr
noncomputable def c4434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4434t⟩
theorem c4434tl_closed : every (GhostNGram.checkLocal c4434M c4434S 1) c4434tl.values = true := by
  decide +kernel
theorem c4434tr_closed : every (GhostNGram.checkLocal c4434M c4434S 1) c4434tr.values = true := by
  decide +kernel
theorem c4434t_closed : every (GhostNGram.checkLocal c4434M c4434S 1) c4434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4434tl c4434tr (by decide +kernel) c4434tl_closed c4434tr_closed
noncomputable def c4434 : VerifiedNonhalting4 := ⟨c4434M,
  GhostNGram.check_neverHalts c4434M c4434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4434t_closed)⟩
noncomputable def c4435M : Machine 4 := unpackMachine4 23078372677
noncomputable def c4435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c3030f3cfc
noncomputable def c4435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcffefff8cff33fbcfef3f7c32f0f83fe
noncomputable def c4435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4435tl c4435tr
noncomputable def c4435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4435t⟩
theorem c4435tl_closed : every (GhostNGram.checkLocal c4435M c4435S 1) c4435tl.values = true := by
  decide +kernel
theorem c4435tr_closed : every (GhostNGram.checkLocal c4435M c4435S 1) c4435tr.values = true := by
  decide +kernel
theorem c4435t_closed : every (GhostNGram.checkLocal c4435M c4435S 1) c4435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4435tl c4435tr (by decide +kernel) c4435tl_closed c4435tr_closed
noncomputable def c4435 : VerifiedNonhalting4 := ⟨c4435M,
  GhostNGram.check_neverHalts c4435M c4435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4435t_closed)⟩
noncomputable def c4436M : Machine 4 := unpackMachine4 23078380677
noncomputable def c4436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133f4ffcfff00f1f0f0cfc00c3c3030f3cfc
noncomputable def c4436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3fe3ffbffef0cbc3e0ff4ffdfff7cfe
noncomputable def c4436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4436tl c4436tr
noncomputable def c4436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4436t⟩
theorem c4436tl_closed : every (GhostNGram.checkLocal c4436M c4436S 1) c4436tl.values = true := by
  decide +kernel
theorem c4436tr_closed : every (GhostNGram.checkLocal c4436M c4436S 1) c4436tr.values = true := by
  decide +kernel
theorem c4436t_closed : every (GhostNGram.checkLocal c4436M c4436S 1) c4436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4436tl c4436tr (by decide +kernel) c4436tl_closed c4436tr_closed
noncomputable def c4436 : VerifiedNonhalting4 := ⟨c4436M,
  GhostNGram.check_neverHalts c4436M c4436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4436t_closed)⟩
noncomputable def c4437M : Machine 4 := unpackMachine4 23078388677
noncomputable def c4437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfffff8cff0ffbc32f0f8ffe33f7cfc03c4c3c00c3c3033f3cfd
noncomputable def c4437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4437t⟩
theorem c4437t_closed : every (GhostNGram.checkLocal c4437M c4437S 1) c4437t.values = true := by
  decide +kernel
noncomputable def c4437 : VerifiedNonhalting4 := ⟨c4437M,
  GhostNGram.check_neverHalts c4437M c4437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4437t_closed)⟩
noncomputable def c4438M : Machine 4 := unpackMachine4 23078396677
noncomputable def c4438tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0f8f032fc0c8f0fdfcff000f1fc3f433fc3c3f3f0fcfc0f00030fc0c0303c0c3f0f3fc
noncomputable def c4438tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcffc33ff3cffcf0ffffff830fffc3fc3ffefcff80ffe0cff8f0fefc3f803fe3cff8fffe
noncomputable def c4438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c4438tl c4438tr
noncomputable def c4438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4438t⟩
theorem c4438tl_closed : every (GhostNGram.checkLocal c4438M c4438S 2) c4438tl.values = true := by
  decide +kernel
theorem c4438tr_closed : every (GhostNGram.checkLocal c4438M c4438S 2) c4438tr.values = true := by
  decide +kernel
theorem c4438t_closed : every (GhostNGram.checkLocal c4438M c4438S 2) c4438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c4438tl c4438tr (by decide +kernel) c4438tl_closed c4438tr_closed
noncomputable def c4438 : VerifiedNonhalting4 := ⟨c4438M,
  GhostNGram.check_neverHalts c4438M c4438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4438t_closed)⟩
noncomputable def c4439M : Machine 4 := unpackMachine4 23081460677
noncomputable def c4439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0ffb3fe33340cdc337c3200340f1c3c4c3c00c0c3000c700d
noncomputable def c4439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4439t⟩
theorem c4439t_closed : every (GhostNGram.checkLocal c4439M c4439S 1) c4439t.values = true := by
  decide +kernel
noncomputable def c4439 : VerifiedNonhalting4 := ⟨c4439M,
  GhostNGram.check_neverHalts c4439M c4439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4439t_closed)⟩
noncomputable def c4440M : Machine 4 := unpackMachine4 23081468677
noncomputable def c4440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8cfff0cb03e0ff80f1c3c4c3c00c3c3030c4ccd
noncomputable def c4440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c4440t⟩
theorem c4440t_closed : every (GhostNGram.checkLocal c4440M c4440S 1) c4440t.values = true := by
  decide +kernel
noncomputable def c4440 : VerifiedNonhalting4 := ⟨c4440M,
  GhostNGram.check_neverHalts c4440M c4440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4440t_closed)⟩
noncomputable def c4441M : Machine 4 := unpackMachine4 23081500677
noncomputable def c4441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10c34f3c00c433133c0ff000c0c303cc0c3c
noncomputable def c4441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffff20ff8cfff0cbf3233343cd3f37cf2
noncomputable def c4441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4441tl c4441tr
noncomputable def c4441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4441t⟩
theorem c4441tl_closed : every (GhostNGram.checkLocal c4441M c4441S 1) c4441tl.values = true := by
  decide +kernel
theorem c4441tr_closed : every (GhostNGram.checkLocal c4441M c4441S 1) c4441tr.values = true := by
  decide +kernel
theorem c4441t_closed : every (GhostNGram.checkLocal c4441M c4441S 1) c4441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4441tl c4441tr (by decide +kernel) c4441tl_closed c4441tr_closed
noncomputable def c4441 : VerifiedNonhalting4 := ⟨c4441M,
  GhostNGram.check_neverHalts c4441M c4441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4441t_closed)⟩
noncomputable def c4442M : Machine 4 := unpackMachine4 23081508677
noncomputable def c4442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337cf133340f100c0c3cf0f0cf1
noncomputable def c4442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffffe33fc3fe0cf8f3efcf8ffe
noncomputable def c4442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4442tl c4442tr
noncomputable def c4442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4442t⟩
theorem c4442tl_closed : every (GhostNGram.checkLocal c4442M c4442S 1) c4442tl.values = true := by
  decide +kernel
theorem c4442tr_closed : every (GhostNGram.checkLocal c4442M c4442S 1) c4442tr.values = true := by
  decide +kernel
theorem c4442t_closed : every (GhostNGram.checkLocal c4442M c4442S 1) c4442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4442tl c4442tr (by decide +kernel) c4442tl_closed c4442tr_closed
noncomputable def c4442 : VerifiedNonhalting4 := ⟨c4442M,
  GhostNGram.check_neverHalts c4442M c4442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4442t_closed)⟩
noncomputable def c4443M : Machine 4 := unpackMachine4 23081532677
noncomputable def c4443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefff8cfdf3f7c3c00c0c3c03c7c32
noncomputable def c4443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4443t⟩
theorem c4443t_closed : every (GhostNGram.checkLocal c4443M c4443S 1) c4443t.values = true := by
  decide +kernel
noncomputable def c4443 : VerifiedNonhalting4 := ⟨c4443M,
  GhostNGram.check_neverHalts c4443M c4443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4443t_closed)⟩
noncomputable def c4444M : Machine 4 := unpackMachine4 23081540677
noncomputable def c4444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff3ffbc320ffbffe33f40f1f0f4c3c00c3c30f0c7cfd
noncomputable def c4444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4444t⟩
theorem c4444t_closed : every (GhostNGram.checkLocal c4444M c4444S 1) c4444t.values = true := by
  decide +kernel
noncomputable def c4444 : VerifiedNonhalting4 := ⟨c4444M,
  GhostNGram.check_neverHalts c4444M c4444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4444t_closed)⟩
noncomputable def c4445M : Machine 4 := unpackMachine4 23081548677
noncomputable def c4445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff3ffbc3e0ffbffef3f40f133f4c3c00c3c30f0c7c32
noncomputable def c4445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4445t⟩
theorem c4445t_closed : every (GhostNGram.checkLocal c4445M c4445S 1) c4445t.values = true := by
  decide +kernel
noncomputable def c4445 : VerifiedNonhalting4 := ⟨c4445M,
  GhostNGram.check_neverHalts c4445M c4445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4445t_closed)⟩
noncomputable def c4446M : Machine 4 := unpackMachine4 23081572677
noncomputable def c4446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1f0f4ffcfff3c3133f3cfc00c3c3030f03fc
noncomputable def c4446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcffefff8cff33fbcfef3f7c32f0f83fe
noncomputable def c4446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4446tl c4446tr
noncomputable def c4446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4446t⟩
theorem c4446tl_closed : every (GhostNGram.checkLocal c4446M c4446S 1) c4446tl.values = true := by
  decide +kernel
theorem c4446tr_closed : every (GhostNGram.checkLocal c4446M c4446S 1) c4446tr.values = true := by
  decide +kernel
theorem c4446t_closed : every (GhostNGram.checkLocal c4446M c4446S 1) c4446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4446tl c4446tr (by decide +kernel) c4446tl_closed c4446tr_closed
noncomputable def c4446 : VerifiedNonhalting4 := ⟨c4446M,
  GhostNGram.check_neverHalts c4446M c4446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4446t_closed)⟩
noncomputable def c4447M : Machine 4 := unpackMachine4 23081580677
noncomputable def c4447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40f10fc7c3d33f0ffc00c3c3030f3c31
noncomputable def c4447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcffefff8cfff0fbcfe3ff7ffdf0c83fe
noncomputable def c4447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4447tl c4447tr
noncomputable def c4447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4447t⟩
theorem c4447tl_closed : every (GhostNGram.checkLocal c4447M c4447S 1) c4447tl.values = true := by
  decide +kernel
theorem c4447tr_closed : every (GhostNGram.checkLocal c4447M c4447S 1) c4447tr.values = true := by
  decide +kernel
theorem c4447t_closed : every (GhostNGram.checkLocal c4447M c4447S 1) c4447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4447tl c4447tr (by decide +kernel) c4447tl_closed c4447tr_closed
noncomputable def c4447 : VerifiedNonhalting4 := ⟨c4447M,
  GhostNGram.check_neverHalts c4447M c4447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4447t_closed)⟩
noncomputable def c4448M : Machine 4 := unpackMachine4 23081588677
noncomputable def c4448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcfff0c83fe03c403030f0cfd
noncomputable def c4448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4448t⟩
theorem c4448t_closed : every (GhostNGram.checkLocal c4448M c4448S 1) c4448t.values = true := by
  decide +kernel
noncomputable def c4448 : VerifiedNonhalting4 := ⟨c4448M,
  GhostNGram.check_neverHalts c4448M c4448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4448t_closed)⟩
noncomputable def c4449M : Machine 4 := unpackMachine4 23084644677
noncomputable def c4449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefffbc3e33f80f100c0c3cf0cbcfe
noncomputable def c4449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4449t⟩
theorem c4449t_closed : every (GhostNGram.checkLocal c4449M c4449S 1) c4449t.values = true := by
  decide +kernel
noncomputable def c4449 : VerifiedNonhalting4 := ⟨c4449M,
  GhostNGram.check_neverHalts c4449M c4449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4449t_closed)⟩
noncomputable def c4450M : Machine 4 := unpackMachine4 23087844677
noncomputable def c4450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xff8cff03c403030f3c32
noncomputable def c4450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4450t⟩
theorem c4450t_closed : every (GhostNGram.checkLocal c4450M c4450S 1) c4450t.values = true := by
  decide +kernel
noncomputable def c4450 : VerifiedNonhalting4 := ⟨c4450M,
  GhostNGram.check_neverHalts c4450M c4450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4450t_closed)⟩
noncomputable def c4451M : Machine 4 := unpackMachine4 23094244677
noncomputable def c4451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe33ffcfef0cbc3e0ff8ffc03c4c3c00c03f033f03f1
noncomputable def c4451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4451t⟩
theorem c4451t_closed : every (GhostNGram.checkLocal c4451M c4451S 1) c4451t.values = true := by
  decide +kernel
noncomputable def c4451 : VerifiedNonhalting4 := ⟨c4451M,
  GhostNGram.check_neverHalts c4451M c4451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4451t_closed)⟩
noncomputable def c4452M : Machine 4 := unpackMachine4 23097460677
noncomputable def c4452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc037ff100373f1c3c43f13fc40313ff3ffc33f003030c0c3cf3f00f1
noncomputable def c4452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33ff3fef3f83fe3ffbc323f37fcd0f370cd3337ccdcf37c3e
noncomputable def c4452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4452tl c4452tr
noncomputable def c4452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4452t⟩
theorem c4452tl_closed : every (GhostNGram.checkLocal c4452M c4452S 1) c4452tl.values = true := by
  decide +kernel
theorem c4452tr_closed : every (GhostNGram.checkLocal c4452M c4452S 1) c4452tr.values = true := by
  decide +kernel
theorem c4452t_closed : every (GhostNGram.checkLocal c4452M c4452S 1) c4452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4452tl c4452tr (by decide +kernel) c4452tl_closed c4452tr_closed
noncomputable def c4452 : VerifiedNonhalting4 := ⟨c4452M,
  GhostNGram.check_neverHalts c4452M c4452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4452t_closed)⟩
noncomputable def c4453M : Machine 4 := unpackMachine4 23097468677
noncomputable def c4453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccdffc4ccd0fc4cf1f3c4ff1fff3cfc3ff3c3c00c0c3c33f00f1
noncomputable def c4453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff3ff83fecffbffec3fbc3e03fbc323f37fcdc0fbcfe
noncomputable def c4453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4453tl c4453tr
noncomputable def c4453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4453t⟩
theorem c4453tl_closed : every (GhostNGram.checkLocal c4453M c4453S 1) c4453tl.values = true := by
  decide +kernel
theorem c4453tr_closed : every (GhostNGram.checkLocal c4453M c4453S 1) c4453tr.values = true := by
  decide +kernel
theorem c4453t_closed : every (GhostNGram.checkLocal c4453M c4453S 1) c4453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4453tl c4453tr (by decide +kernel) c4453tl_closed c4453tr_closed
noncomputable def c4453 : VerifiedNonhalting4 := ⟨c4453M,
  GhostNGram.check_neverHalts c4453M c4453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4453t_closed)⟩
noncomputable def c4454M : Machine 4 := unpackMachine4 23097500677
noncomputable def c4454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc430d0cc4ffc00c40f13cf0ff030f0f3000c0c3033c0cfc
noncomputable def c4454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0ffbf3ef3fbffeffcbf32f3c8fcd33343cdf0cbc3e
noncomputable def c4454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4454tl c4454tr
noncomputable def c4454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4454t⟩
theorem c4454tl_closed : every (GhostNGram.checkLocal c4454M c4454S 1) c4454tl.values = true := by
  decide +kernel
theorem c4454tr_closed : every (GhostNGram.checkLocal c4454M c4454S 1) c4454tr.values = true := by
  decide +kernel
theorem c4454t_closed : every (GhostNGram.checkLocal c4454M c4454S 1) c4454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4454tl c4454tr (by decide +kernel) c4454tl_closed c4454tr_closed
noncomputable def c4454 : VerifiedNonhalting4 := ⟨c4454M,
  GhostNGram.check_neverHalts c4454M c4454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4454t_closed)⟩
noncomputable def c4455M : Machine 4 := unpackMachine4 23097508677
noncomputable def c4455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c83f13334fcd33f0ffc00c0c3c3cf00f1
noncomputable def c4455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3fefff8cff0cfbf3ef3cbff2f0fbcfe
noncomputable def c4455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c4455tl c4455tr
noncomputable def c4455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4455t⟩
theorem c4455tl_closed : every (GhostNGram.checkLocal c4455M c4455S 1) c4455tl.values = true := by
  decide +kernel
theorem c4455tr_closed : every (GhostNGram.checkLocal c4455M c4455S 1) c4455tr.values = true := by
  decide +kernel
theorem c4455t_closed : every (GhostNGram.checkLocal c4455M c4455S 1) c4455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c4455tl c4455tr (by decide +kernel) c4455tl_closed c4455tr_closed
noncomputable def c4455 : VerifiedNonhalting4 := ⟨c4455M,
  GhostNGram.check_neverHalts c4455M c4455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4455t_closed)⟩
noncomputable def c4456M : Machine 4 := unpackMachine4 23097532677
noncomputable def c4456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ffc03c43f133f3cfc00c0c3cf0f0ffc
noncomputable def c4456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcffefff8cfff0fbcfe3ff7ffdf0c83fe
noncomputable def c4456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4456tl c4456tr
noncomputable def c4456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4456t⟩
theorem c4456tl_closed : every (GhostNGram.checkLocal c4456M c4456S 1) c4456tl.values = true := by
  decide +kernel
theorem c4456tr_closed : every (GhostNGram.checkLocal c4456M c4456S 1) c4456tr.values = true := by
  decide +kernel
theorem c4456t_closed : every (GhostNGram.checkLocal c4456M c4456S 1) c4456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4456tl c4456tr (by decide +kernel) c4456tl_closed c4456tr_closed
noncomputable def c4456 : VerifiedNonhalting4 := ⟨c4456M,
  GhostNGram.check_neverHalts c4456M c4456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4456t_closed)⟩
noncomputable def c4457M : Machine 4 := unpackMachine4 23097540677
noncomputable def c4457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40f10fc7c3d33f0ffc00c3c3030f3c31
noncomputable def c4457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcffefff8cfff0fbcfe3ff7ffdf0c83fe
noncomputable def c4457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4457tl c4457tr
noncomputable def c4457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4457t⟩
theorem c4457tl_closed : every (GhostNGram.checkLocal c4457M c4457S 1) c4457tl.values = true := by
  decide +kernel
theorem c4457tr_closed : every (GhostNGram.checkLocal c4457M c4457S 1) c4457tr.values = true := by
  decide +kernel
theorem c4457t_closed : every (GhostNGram.checkLocal c4457M c4457S 1) c4457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4457tl c4457tr (by decide +kernel) c4457tl_closed c4457tr_closed
noncomputable def c4457 : VerifiedNonhalting4 := ⟨c4457M,
  GhostNGram.check_neverHalts c4457M c4457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4457t_closed)⟩
noncomputable def c4458M : Machine 4 := unpackMachine4 23097548677
noncomputable def c4458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff8cfff3fbc32f0f83fe33f40f10fc4cfc00c0c3c3ff0ffd
noncomputable def c4458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4458t⟩
theorem c4458t_closed : every (GhostNGram.checkLocal c4458M c4458S 1) c4458t.values = true := by
  decide +kernel
noncomputable def c4458 : VerifiedNonhalting4 := ⟨c4458M,
  GhostNGram.check_neverHalts c4458M c4458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4458t_closed)⟩
noncomputable def c4459M : Machine 4 := unpackMachine4 23097556677
noncomputable def c4459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8cfd0ff4ffd3ff00f100c0c3c33f03f1
noncomputable def c4459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff3ffbffe33fbcfe0ffbc3f
noncomputable def c4459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4459tl c4459tr
noncomputable def c4459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4459t⟩
theorem c4459tl_closed : every (GhostNGram.checkLocal c4459M c4459S 1) c4459tl.values = true := by
  decide +kernel
theorem c4459tr_closed : every (GhostNGram.checkLocal c4459M c4459S 1) c4459tr.values = true := by
  decide +kernel
theorem c4459t_closed : every (GhostNGram.checkLocal c4459M c4459S 1) c4459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4459tl c4459tr (by decide +kernel) c4459tl_closed c4459tr_closed
noncomputable def c4459 : VerifiedNonhalting4 := ⟨c4459M,
  GhostNGram.check_neverHalts c4459M c4459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4459t_closed)⟩
noncomputable def c4460M : Machine 4 := unpackMachine4 23097572677
noncomputable def c4460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff00f10fc4cfc00c03f030f03fc
noncomputable def c4460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ff8ffefff8cfe3ff7c32f0fbcfe
noncomputable def c4460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4460tl c4460tr
noncomputable def c4460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4460t⟩
theorem c4460tl_closed : every (GhostNGram.checkLocal c4460M c4460S 1) c4460tl.values = true := by
  decide +kernel
theorem c4460tr_closed : every (GhostNGram.checkLocal c4460M c4460S 1) c4460tr.values = true := by
  decide +kernel
theorem c4460t_closed : every (GhostNGram.checkLocal c4460M c4460S 1) c4460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4460tl c4460tr (by decide +kernel) c4460tl_closed c4460tr_closed
noncomputable def c4460 : VerifiedNonhalting4 := ⟨c4460M,
  GhostNGram.check_neverHalts c4460M c4460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4460t_closed)⟩
noncomputable def c4461M : Machine 4 := unpackMachine4 23097580677
noncomputable def c4461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff0ffbffef0f8ffdf0cbcfe33f40f10fc4cfc00c0c3c3ff03fd
noncomputable def c4461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4461t⟩
theorem c4461t_closed : every (GhostNGram.checkLocal c4461M c4461S 1) c4461t.values = true := by
  decide +kernel
noncomputable def c4461 : VerifiedNonhalting4 := ⟨c4461M,
  GhostNGram.check_neverHalts c4461M c4461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4461t_closed)⟩
noncomputable def c4462M : Machine 4 := unpackMachine4 23097588677
noncomputable def c4462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff8cfff3fbc32f0f83fe33f40f10fc4cfc00c0c3c3ff0ffd
noncomputable def c4462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4462t⟩
theorem c4462t_closed : every (GhostNGram.checkLocal c4462M c4462S 1) c4462t.values = true := by
  decide +kernel
noncomputable def c4462 : VerifiedNonhalting4 := ⟨c4462M,
  GhostNGram.check_neverHalts c4462M c4462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4462t_closed)⟩
noncomputable def c4463M : Machine 4 := unpackMachine4 23484644677
noncomputable def c4463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0ff83f2ffc83c3fcc80f1f0c8c3c00c03303cf3cf2
noncomputable def c4463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4463t⟩
theorem c4463t_closed : every (GhostNGram.checkLocal c4463M c4463S 1) c4463t.values = true := by
  decide +kernel
noncomputable def c4463 : VerifiedNonhalting4 := ⟨c4463M,
  GhostNGram.check_neverHalts c4463M c4463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4463t_closed)⟩
noncomputable def c4464M : Machine 4 := unpackMachine4 24124644677
noncomputable def c4464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f10fc4cfc00c03f030f0ffc
noncomputable def c4464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffffe0fcc3fef0f8cfef3f8ffe
noncomputable def c4464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4464tl c4464tr
noncomputable def c4464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4464t⟩
theorem c4464tl_closed : every (GhostNGram.checkLocal c4464M c4464S 1) c4464tl.values = true := by
  decide +kernel
theorem c4464tr_closed : every (GhostNGram.checkLocal c4464M c4464S 1) c4464tr.values = true := by
  decide +kernel
theorem c4464t_closed : every (GhostNGram.checkLocal c4464M c4464S 1) c4464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4464tl c4464tr (by decide +kernel) c4464tl_closed c4464tr_closed
noncomputable def c4464 : VerifiedNonhalting4 := ⟨c4464M,
  GhostNGram.check_neverHalts c4464M c4464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4464t_closed)⟩
noncomputable def c4465M : Machine 4 := unpackMachine4 24188644677
noncomputable def c4465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffffe0fcc3fe33fbcfe3ff83f20fc7c323ff003030f0cfc03c7c3e
noncomputable def c4465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4465t⟩
theorem c4465t_closed : every (GhostNGram.checkLocal c4465M c4465S 1) c4465t.values = true := by
  decide +kernel
noncomputable def c4465 : VerifiedNonhalting4 := ⟨c4465M,
  GhostNGram.check_neverHalts c4465M c4465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4465t_closed)⟩
noncomputable def c4466M : Machine 4 := unpackMachine4 23487844677
noncomputable def c4466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3fef3cbff20f0c0f1f0c8c3c00c03303cf3f32
noncomputable def c4466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4466t⟩
theorem c4466t_closed : every (GhostNGram.checkLocal c4466M c4466S 1) c4466t.values = true := by
  decide +kernel
noncomputable def c4466 : VerifiedNonhalting4 := ⟨c4466M,
  GhostNGram.check_neverHalts c4466M c4466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4466t_closed)⟩
noncomputable def c4467M : Machine 4 := unpackMachine4 24127844677
noncomputable def c4467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff0ffbc3ef3fbffe0fc4ffc03c4c3c00c03f033f3c32
noncomputable def c4467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4467t⟩
theorem c4467t_closed : every (GhostNGram.checkLocal c4467M c4467S 1) c4467t.values = true := by
  decide +kernel
noncomputable def c4467 : VerifiedNonhalting4 := ⟨c4467M,
  GhostNGram.check_neverHalts c4467M c4467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4467t_closed)⟩
noncomputable def c4468M : Machine 4 := unpackMachine4 24191844677
noncomputable def c4468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffffffbcfe0ff83f3f0c80f10fc4cfc00c0c3c3ff3c3e
noncomputable def c4468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4468t⟩
theorem c4468t_closed : every (GhostNGram.checkLocal c4468M c4468S 1) c4468t.values = true := by
  decide +kernel
noncomputable def c4468 : VerifiedNonhalting4 := ⟨c4468M,
  GhostNGram.check_neverHalts c4468M c4468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4468t_closed)⟩
noncomputable def c4469M : Machine 4 := unpackMachine4 24451060677
noncomputable def c4469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fc3ff0f37c320f0c0f10034c3c00c0c3000c40cd
noncomputable def c4469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4469t⟩
theorem c4469t_closed : every (GhostNGram.checkLocal c4469M c4469S 1) c4469t.values = true := by
  decide +kernel
noncomputable def c4469 : VerifiedNonhalting4 := ⟨c4469M,
  GhostNGram.check_neverHalts c4469M c4469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4469t_closed)⟩
noncomputable def c4470M : Machine 4 := unpackMachine4 24451076677
noncomputable def c4470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc0ff33fc3c3000c0c300fc3cd00340cd00c403030c0c3c03c7c32
noncomputable def c4470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4470t⟩
theorem c4470t_closed : every (GhostNGram.checkLocal c4470M c4470S 1) c4470t.values = true := by
  decide +kernel
noncomputable def c4470 : VerifiedNonhalting4 := ⟨c4470M,
  GhostNGram.check_neverHalts c4470M c4470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4470t_closed)⟩
noncomputable def c4471M : Machine 4 := unpackMachine4 24451092677
noncomputable def c4471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ffffcbf32f3c83c30f340f10334c3c00c03303cf3c32
noncomputable def c4471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4471t⟩
theorem c4471t_closed : every (GhostNGram.checkLocal c4471M c4471S 1) c4471t.values = true := by
  decide +kernel
noncomputable def c4471 : VerifiedNonhalting4 := ⟨c4471M,
  GhostNGram.check_neverHalts c4471M c4471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4471t_closed)⟩
noncomputable def c4472M : Machine 4 := unpackMachine4 24451140677
noncomputable def c4472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d03f4cfdf0c40f100c3c3030f0c3d
noncomputable def c4472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3c33ff7ffdf0c8cff
noncomputable def c4472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4472tl c4472tr
noncomputable def c4472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4472t⟩
theorem c4472tl_closed : every (GhostNGram.checkLocal c4472M c4472S 1) c4472tl.values = true := by
  decide +kernel
theorem c4472tr_closed : every (GhostNGram.checkLocal c4472M c4472S 1) c4472tr.values = true := by
  decide +kernel
theorem c4472t_closed : every (GhostNGram.checkLocal c4472M c4472S 1) c4472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4472tl c4472tr (by decide +kernel) c4472tl_closed c4472tr_closed
noncomputable def c4472 : VerifiedNonhalting4 := ⟨c4472M,
  GhostNGram.check_neverHalts c4472M c4472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4472t_closed)⟩
noncomputable def c4473M : Machine 4 := unpackMachine4 24451156677
noncomputable def c4473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff30fc0ff33fc3fdf0c80f100c0c3c03f43c3
noncomputable def c4473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4473t⟩
theorem c4473t_closed : every (GhostNGram.checkLocal c4473M c4473S 1) c4473t.values = true := by
  decide +kernel
noncomputable def c4473 : VerifiedNonhalting4 := ⟨c4473M,
  GhostNGram.check_neverHalts c4473M c4473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4473t_closed)⟩
noncomputable def c4474M : Machine 4 := unpackMachine4 24534244677
noncomputable def c4474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0f3bff203383c3fcc80f1f0c8c3c00c03303cf3cf2
noncomputable def c4474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4474t⟩
theorem c4474t_closed : every (GhostNGram.checkLocal c4474M c4474S 1) c4474t.values = true := by
  decide +kernel
noncomputable def c4474 : VerifiedNonhalting4 := ⟨c4474M,
  GhostNGram.check_neverHalts c4474M c4474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4474t_closed)⟩
noncomputable def c4475M : Machine 4 := unpackMachine4 24566244677
noncomputable def c4475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3c333fc3fe03fbcfefffbc3203c43f133f00300fc0c3c3ff3c3e
noncomputable def c4475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4475t⟩
theorem c4475t_closed : every (GhostNGram.checkLocal c4475M c4475S 1) c4475t.values = true := by
  decide +kernel
noncomputable def c4475 : VerifiedNonhalting4 := ⟨c4475M,
  GhostNGram.check_neverHalts c4475M c4475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4475t_closed)⟩
noncomputable def c4476M : Machine 4 := unpackMachine4 24707044677
noncomputable def c4476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc3c3f3cbff233fc0f1f0c8c3c00c03303cf3f32
noncomputable def c4476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4476t⟩
theorem c4476t_closed : every (GhostNGram.checkLocal c4476M c4476S 1) c4476t.values = true := by
  decide +kernel
noncomputable def c4476 : VerifiedNonhalting4 := ⟨c4476M,
  GhostNGram.check_neverHalts c4476M c4476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4476t_closed)⟩
noncomputable def c4477M : Machine 4 := unpackMachine4 24771060677
noncomputable def c4477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0ccff0f3400d0337c320cc4c3c00c4cf000c0c303fc00f1
noncomputable def c4477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4477t⟩
theorem c4477t_closed : every (GhostNGram.checkLocal c4477M c4477S 1) c4477t.values = true := by
  decide +kernel
noncomputable def c4477 : VerifiedNonhalting4 := ⟨c4477M,
  GhostNGram.check_neverHalts c4477M c4477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4477t_closed)⟩
noncomputable def c4478M : Machine 4 := unpackMachine4 24771092677
noncomputable def c4478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f3c0cc4ff000c033033c0c3c
noncomputable def c4478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffff2f0cbf32f3c83c3
noncomputable def c4478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4478tl c4478tr
noncomputable def c4478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4478t⟩
theorem c4478tl_closed : every (GhostNGram.checkLocal c4478M c4478S 1) c4478tl.values = true := by
  decide +kernel
theorem c4478tr_closed : every (GhostNGram.checkLocal c4478M c4478S 1) c4478tr.values = true := by
  decide +kernel
theorem c4478t_closed : every (GhostNGram.checkLocal c4478M c4478S 1) c4478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4478tl c4478tr (by decide +kernel) c4478tl_closed c4478tr_closed
noncomputable def c4478 : VerifiedNonhalting4 := ⟨c4478M,
  GhostNGram.check_neverHalts c4478M c4478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4478t_closed)⟩
noncomputable def c4479M : Machine 4 := unpackMachine4 24771108677
noncomputable def c4479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c320cc40f10f34c3c00c0cf03fc0f3c
noncomputable def c4479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc0c3fccbcf2ffc83c3
noncomputable def c4479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4479tl c4479tr
noncomputable def c4479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4479t⟩
theorem c4479tl_closed : every (GhostNGram.checkLocal c4479M c4479S 1) c4479tl.values = true := by
  decide +kernel
theorem c4479tr_closed : every (GhostNGram.checkLocal c4479M c4479S 1) c4479tr.values = true := by
  decide +kernel
theorem c4479t_closed : every (GhostNGram.checkLocal c4479M c4479S 1) c4479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4479tl c4479tr (by decide +kernel) c4479tl_closed c4479tr_closed
noncomputable def c4479 : VerifiedNonhalting4 := ⟨c4479M,
  GhostNGram.check_neverHalts c4479M c4479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4479t_closed)⟩
noncomputable def c4480M : Machine 4 := unpackMachine4 24771140677
noncomputable def c4480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f433103c7c3d3fc0c3c00c3c3033c3c31
noncomputable def c4480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0c83c30ff4ffdfff4cff
noncomputable def c4480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4480tl c4480tr
noncomputable def c4480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4480t⟩
theorem c4480tl_closed : every (GhostNGram.checkLocal c4480M c4480S 1) c4480tl.values = true := by
  decide +kernel
theorem c4480tr_closed : every (GhostNGram.checkLocal c4480M c4480S 1) c4480tr.values = true := by
  decide +kernel
theorem c4480t_closed : every (GhostNGram.checkLocal c4480M c4480S 1) c4480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4480tl c4480tr (by decide +kernel) c4480tl_closed c4480tr_closed
noncomputable def c4480 : VerifiedNonhalting4 := ⟨c4480M,
  GhostNGram.check_neverHalts c4480M c4480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4480t_closed)⟩
noncomputable def c4481M : Machine 4 := unpackMachine4 24771188677
noncomputable def c4481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fc3fff0c83f20f0c33103c4ff000c0cf030f03fd
noncomputable def c4481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4481t⟩
theorem c4481t_closed : every (GhostNGram.checkLocal c4481M c4481S 1) c4481t.values = true := by
  decide +kernel
noncomputable def c4481 : VerifiedNonhalting4 := ⟨c4481M,
  GhostNGram.check_neverHalts c4481M c4481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4481t_closed)⟩
noncomputable def c4482M : Machine 4 := unpackMachine4 24835044677
noncomputable def c4482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0f0fff2030ccfffccbc320cc8f3c00c0c3c03c7cf2
noncomputable def c4482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4482t⟩
theorem c4482t_closed : every (GhostNGram.checkLocal c4482M c4482S 1) c4482t.values = true := by
  decide +kernel
noncomputable def c4482 : VerifiedNonhalting4 := ⟨c4482M,
  GhostNGram.check_neverHalts c4482M c4482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4482t_closed)⟩
noncomputable def c4483M : Machine 4 := unpackMachine4 25039844677
noncomputable def c4483tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca0405580003829de603b6fb1379b6adbec9de6dab6fb27798000bc40012dab6f5000480edbbc00000000600002800058c4de60002f1137980edbec
noncomputable def c4483tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x137c000089f9df0000227c0001daf483000156d520c00000ed797bcee76d70d809bd5b5c36026e001f0daf3b8007c36026e76d70daf3bd5b5c36
noncomputable def c4483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3245787317122) c4483tll c4483tlr
noncomputable def c4483trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x137980076df9de6001db7e77c00eddd74df0dab775e77c36addd7026edab6b3ef3bb6adacf000a001dabc09b80edacfbcee03b6b3d37c00eddd7
noncomputable def c4483trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9bd5bb9e3bcef56ee78ef3b80119e3026e76ee78ef3b9dbb9e34de756d5b7e779d5b56df4de676d5b7e7799db56df001356d5b7c09b80119e3
noncomputable def c4483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1239111391) c4483trl c4483trr
noncomputable def c4483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57334439) c4483tl c4483tr
noncomputable def c4483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2ada9db56d5a03b40038000), (unpackWindows 7 3 5 0x179dc09bcef34de600240028000), c4483t⟩
theorem c4483tll_closed : every (GhostNGram.checkLocal c4483M c4483S 2) c4483tll.values = true := by
  decide +kernel
theorem c4483tlr_closed : every (GhostNGram.checkLocal c4483M c4483S 2) c4483tlr.values = true := by
  decide +kernel
theorem c4483tl_closed : every (GhostNGram.checkLocal c4483M c4483S 2) c4483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3245787317122) c4483tll c4483tlr (by decide +kernel) c4483tll_closed c4483tlr_closed
theorem c4483trl_closed : every (GhostNGram.checkLocal c4483M c4483S 2) c4483trl.values = true := by
  decide +kernel
theorem c4483trr_closed : every (GhostNGram.checkLocal c4483M c4483S 2) c4483trr.values = true := by
  decide +kernel
theorem c4483tr_closed : every (GhostNGram.checkLocal c4483M c4483S 2) c4483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1239111391) c4483trl c4483trr (by decide +kernel) c4483trl_closed c4483trr_closed
theorem c4483t_closed : every (GhostNGram.checkLocal c4483M c4483S 2) c4483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57334439) c4483tl c4483tr (by decide +kernel) c4483tl_closed c4483tr_closed
noncomputable def c4483 : VerifiedNonhalting4 := ⟨c4483M,
  GhostNGram.check_neverHalts c4483M c4483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4483t_closed)⟩
noncomputable def c4484M : Machine 4 := unpackMachine4 25062244677
noncomputable def c4484tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x337cb66dbcc4df203b6f3337c80edbcc4df2d9b6f3337c800089c00000000600002800058c4df2000227000480edbbc
noncomputable def c4484tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x26f36cf2d809b9db3cb6be6e76cf2d809b8007cb60000000ca040558000382be620000e0af9b8007cb6
noncomputable def c4484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1265032148) c4484tll c4484tlr
noncomputable def c4484trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1276cdb7d37c80076c7cdf2001db1c000366daa7000076bd20c0004db5483000003b5e5c00280076af
noncomputable def c4484trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbe6ed9b679ef9b80ed9e7026ed9b679f37ccdb36dfcdf276cdb7c004cdb36df4df336cdb7c09b80ed9e7
noncomputable def c4484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1339121415903) c4484trl c4484trr
noncomputable def c4484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271638596790) c4484tl c4484tr
noncomputable def c4484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26d99db36cda03b40038000), (unpackWindows 7 3 5 0x19be537cdf37026e00240028000), c4484t⟩
theorem c4484tll_closed : every (GhostNGram.checkLocal c4484M c4484S 2) c4484tll.values = true := by
  decide +kernel
theorem c4484tlr_closed : every (GhostNGram.checkLocal c4484M c4484S 2) c4484tlr.values = true := by
  decide +kernel
theorem c4484tl_closed : every (GhostNGram.checkLocal c4484M c4484S 2) c4484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1265032148) c4484tll c4484tlr (by decide +kernel) c4484tll_closed c4484tlr_closed
theorem c4484trl_closed : every (GhostNGram.checkLocal c4484M c4484S 2) c4484trl.values = true := by
  decide +kernel
theorem c4484trr_closed : every (GhostNGram.checkLocal c4484M c4484S 2) c4484trr.values = true := by
  decide +kernel
theorem c4484tr_closed : every (GhostNGram.checkLocal c4484M c4484S 2) c4484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1339121415903) c4484trl c4484trr (by decide +kernel) c4484trl_closed c4484trr_closed
theorem c4484t_closed : every (GhostNGram.checkLocal c4484M c4484S 2) c4484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271638596790) c4484tl c4484tr (by decide +kernel) c4484tl_closed c4484tr_closed
noncomputable def c4484 : VerifiedNonhalting4 := ⟨c4484M,
  GhostNGram.check_neverHalts c4484M c4484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4484t_closed)⟩
noncomputable def c4485M : Machine 4 := unpackMachine4 25071844677
noncomputable def c4485tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3fc0fcf0fe3cff8fffe0fff000f1000c0303c0cff0f032
noncomputable def c4485tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cffcf3ff3c3fff0ff00ffff3ff
noncomputable def c4485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12543) c4485tl c4485tr
noncomputable def c4485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4485t⟩
theorem c4485tl_closed : every (GhostNGram.checkLocal c4485M c4485S 2) c4485tl.values = true := by
  decide +kernel
theorem c4485tr_closed : every (GhostNGram.checkLocal c4485M c4485S 2) c4485tr.values = true := by
  decide +kernel
theorem c4485t_closed : every (GhostNGram.checkLocal c4485M c4485S 2) c4485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12543) c4485tl c4485tr (by decide +kernel) c4485tl_closed c4485tr_closed
noncomputable def c4485 : VerifiedNonhalting4 := ⟨c4485M,
  GhostNGram.check_neverHalts c4485M c4485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4485t_closed)⟩
noncomputable def c4486M : Machine 4 := unpackMachine4 25091060677
noncomputable def c4486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0f370cdc0340cd33340f1c3c4c3c00c0c3000c400d
noncomputable def c4486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfff3f33fcfc323f37fcd0fcfff3
noncomputable def c4486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c4486tl c4486tr
noncomputable def c4486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4486t⟩
theorem c4486tl_closed : every (GhostNGram.checkLocal c4486M c4486S 1) c4486tl.values = true := by
  decide +kernel
theorem c4486tr_closed : every (GhostNGram.checkLocal c4486M c4486S 1) c4486tr.values = true := by
  decide +kernel
theorem c4486t_closed : every (GhostNGram.checkLocal c4486M c4486S 1) c4486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c4486tl c4486tr (by decide +kernel) c4486tl_closed c4486tr_closed
noncomputable def c4486 : VerifiedNonhalting4 := ⟨c4486M,
  GhostNGram.check_neverHalts c4486M c4486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4486t_closed)⟩
noncomputable def c4487M : Machine 4 := unpackMachine4 25091076677
noncomputable def c4487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c32c0ccfcd3337ccdff340f1c3c4c3c00c3c3030c7c0d
noncomputable def c4487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffff3c0ff3f3f3cc3f33fcf0ff
noncomputable def c4487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c4487tl c4487tr
noncomputable def c4487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4487t⟩
theorem c4487tl_closed : every (GhostNGram.checkLocal c4487M c4487S 1) c4487tl.values = true := by
  decide +kernel
theorem c4487tr_closed : every (GhostNGram.checkLocal c4487M c4487S 1) c4487tr.values = true := by
  decide +kernel
theorem c4487t_closed : every (GhostNGram.checkLocal c4487M c4487S 1) c4487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c4487tl c4487tr (by decide +kernel) c4487tl_closed c4487tr_closed
noncomputable def c4487 : VerifiedNonhalting4 := ⟨c4487M,
  GhostNGram.check_neverHalts c4487M c4487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4487t_closed)⟩
noncomputable def c4488M : Machine 4 := unpackMachine4 25091140677
noncomputable def c4488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c3100c3c3030f00f1
noncomputable def c4488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfffff7c320fcfcff
noncomputable def c4488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4488tl c4488tr
noncomputable def c4488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4488t⟩
theorem c4488tl_closed : every (GhostNGram.checkLocal c4488M c4488S 1) c4488tl.values = true := by
  decide +kernel
theorem c4488tr_closed : every (GhostNGram.checkLocal c4488M c4488S 1) c4488tr.values = true := by
  decide +kernel
theorem c4488t_closed : every (GhostNGram.checkLocal c4488M c4488S 1) c4488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4488tl c4488tr (by decide +kernel) c4488tl_closed c4488tr_closed
noncomputable def c4488 : VerifiedNonhalting4 := ⟨c4488M,
  GhostNGram.check_neverHalts c4488M c4488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4488t_closed)⟩
noncomputable def c4489M : Machine 4 := unpackMachine4 25091156677
noncomputable def c4489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffcffdf0c80f100c0c3c33f43f3
noncomputable def c4489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4489t⟩
theorem c4489t_closed : every (GhostNGram.checkLocal c4489M c4489S 1) c4489t.values = true := by
  decide +kernel
noncomputable def c4489 : VerifiedNonhalting4 := ⟨c4489M,
  GhostNGram.check_neverHalts c4489M c4489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4489t_closed)⟩
noncomputable def c4490M : Machine 4 := unpackMachine4 25350244677
noncomputable def c4490tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fc03ff0c3fc303f3c0fcf0ff3c03c0c0f00ff0000c0c030300f0f03c
noncomputable def c4490tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc03b30cecc0c8f032fc0c830f1cc3c73ffcf3ff03ffc003c40ff1
noncomputable def c4490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c4490tll c4490tlr
noncomputable def c4490trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff33ffcc0ff3ccfccf3f30ffcf3fce3ff38f3ce0cf3b33ce0ff3833f3
noncomputable def c4490trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fffcfff0cfff33ff03ffc03ff30fff30fff03fc30ff3c3ffc3ff
noncomputable def c4490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49407) c4490trl c4490trr
noncomputable def c4490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c4490tl c4490tr
noncomputable def c4490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30fc300), c4490t⟩
theorem c4490tll_closed : every (GhostNGram.checkLocal c4490M c4490S 2) c4490tll.values = true := by
  decide +kernel
theorem c4490tlr_closed : every (GhostNGram.checkLocal c4490M c4490S 2) c4490tlr.values = true := by
  decide +kernel
theorem c4490tl_closed : every (GhostNGram.checkLocal c4490M c4490S 2) c4490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c4490tll c4490tlr (by decide +kernel) c4490tll_closed c4490tlr_closed
theorem c4490trl_closed : every (GhostNGram.checkLocal c4490M c4490S 2) c4490trl.values = true := by
  decide +kernel
theorem c4490trr_closed : every (GhostNGram.checkLocal c4490M c4490S 2) c4490trr.values = true := by
  decide +kernel
theorem c4490tr_closed : every (GhostNGram.checkLocal c4490M c4490S 2) c4490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49407) c4490trl c4490trr (by decide +kernel) c4490trl_closed c4490trr_closed
theorem c4490t_closed : every (GhostNGram.checkLocal c4490M c4490S 2) c4490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c4490tl c4490tr (by decide +kernel) c4490tl_closed c4490tr_closed
noncomputable def c4490 : VerifiedNonhalting4 := ⟨c4490M,
  GhostNGram.check_neverHalts c4490M c4490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4490t_closed)⟩
noncomputable def c4491M : Machine 4 := unpackMachine4 25359844677
noncomputable def c4491tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf380ff13c0c8f0ce0cff03ffc000c00ff00c0f000f1
noncomputable def c4491tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ffc30ff00fffc3ff3ffcfc03f3c3ccf3f303fcfc0ff
noncomputable def c4491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c4491tl c4491tr
noncomputable def c4491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4491t⟩
theorem c4491tl_closed : every (GhostNGram.checkLocal c4491M c4491S 2) c4491tl.values = true := by
  decide +kernel
theorem c4491tr_closed : every (GhostNGram.checkLocal c4491M c4491S 2) c4491tr.values = true := by
  decide +kernel
theorem c4491t_closed : every (GhostNGram.checkLocal c4491M c4491S 2) c4491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c4491tl c4491tr (by decide +kernel) c4491tl_closed c4491tr_closed
noncomputable def c4491 : VerifiedNonhalting4 := ⟨c4491M,
  GhostNGram.check_neverHalts c4491M c4491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4491t_closed)⟩
noncomputable def c4492M : Machine 4 := unpackMachine4 25366244677
noncomputable def c4492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323ff00f10fc4f3c00c03f030f0cfc
noncomputable def c4492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffffceffcbc0ef3383f3
noncomputable def c4492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4492tl c4492tr
noncomputable def c4492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4492t⟩
theorem c4492tl_closed : every (GhostNGram.checkLocal c4492M c4492S 1) c4492tl.values = true := by
  decide +kernel
theorem c4492tr_closed : every (GhostNGram.checkLocal c4492M c4492S 1) c4492tr.values = true := by
  decide +kernel
theorem c4492t_closed : every (GhostNGram.checkLocal c4492M c4492S 1) c4492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4492tl c4492tr (by decide +kernel) c4492tl_closed c4492tr_closed
noncomputable def c4492 : VerifiedNonhalting4 := ⟨c4492M,
  GhostNGram.check_neverHalts c4492M c4492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4492t_closed)⟩
noncomputable def c4493M : Machine 4 := unpackMachine4 25372644677
noncomputable def c4493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccbcf20fc4032f0c8cfc3ff0c3c00c03f03cf00f1
noncomputable def c4493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff03cc3f333fff0ef33bc0e0038c0e3c3bfce
noncomputable def c4493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4493tl c4493tr
noncomputable def c4493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4493t⟩
theorem c4493tl_closed : every (GhostNGram.checkLocal c4493M c4493S 1) c4493tl.values = true := by
  decide +kernel
theorem c4493tr_closed : every (GhostNGram.checkLocal c4493M c4493S 1) c4493tr.values = true := by
  decide +kernel
theorem c4493t_closed : every (GhostNGram.checkLocal c4493M c4493S 1) c4493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4493tl c4493tr (by decide +kernel) c4493tl_closed c4493tr_closed
noncomputable def c4493 : VerifiedNonhalting4 := ⟨c4493M,
  GhostNGram.check_neverHalts c4493M c4493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4493t_closed)⟩
noncomputable def c4494M : Machine 4 := unpackMachine4 25375844677
noncomputable def c4494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c80f10fc7c323cf0cfc00c03f030f0ffc
noncomputable def c4494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcf3f03fccffff383f3f03bf0ef338c3f
noncomputable def c4494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4494tl c4494tr
noncomputable def c4494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4494t⟩
theorem c4494tl_closed : every (GhostNGram.checkLocal c4494M c4494S 1) c4494tl.values = true := by
  decide +kernel
theorem c4494tr_closed : every (GhostNGram.checkLocal c4494M c4494S 1) c4494tr.values = true := by
  decide +kernel
theorem c4494t_closed : every (GhostNGram.checkLocal c4494M c4494S 1) c4494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4494tl c4494tr (by decide +kernel) c4494tl_closed c4494tr_closed
noncomputable def c4494 : VerifiedNonhalting4 := ⟨c4494M,
  GhostNGram.check_neverHalts c4494M c4494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4494t_closed)⟩
noncomputable def c4495M : Machine 4 := unpackMachine4 25382244677
noncomputable def c4495tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcdf203b6f30aba80edbbc2aead9b6ef2b7c80edbcc000ad7a5632b7c800089c0000000060000035e9180000a000163337c800089c
noncomputable def c4495tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5d6e76cf2d8055cdafaa65d6e001f2daf9b8007cb601560000e0af988000382cdf2d9b6f3000000032810000f48ca040559dafaa6
noncomputable def c4495tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2988414786508) c4495tll c4495tlr
noncomputable def c4495trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcdf2001db1c00280076af000b36cdabeb7c80076c7000136bd20c00000ed7975d6f36cf2daf9bcdb3cb6000076bd20c000366d797
noncomputable def c4495trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbe6ed9b679d75b80ed9e7be6e03b679d75bb66d9e72aeb36cdb7eb7ccdb36df2aea76cdb7eb7c9db36dfcdf276cdb7f37ccdb36df
noncomputable def c4495tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23008303575) c4495trl c4495trr
noncomputable def c4495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271588265142) c4495tl c4495tr
noncomputable def c4495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4db33b6736bced7b66d01dad7a40038000), (unpackWindows 8 3 5 0xcdf35be6f9baeb72aea02ac0028000), c4495t⟩
theorem c4495tll_closed : every (GhostNGram.checkLocal c4495M c4495S 2) c4495tll.values = true := by
  decide +kernel
theorem c4495tlr_closed : every (GhostNGram.checkLocal c4495M c4495S 2) c4495tlr.values = true := by
  decide +kernel
theorem c4495tl_closed : every (GhostNGram.checkLocal c4495M c4495S 2) c4495tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2988414786508) c4495tll c4495tlr (by decide +kernel) c4495tll_closed c4495tlr_closed
theorem c4495trl_closed : every (GhostNGram.checkLocal c4495M c4495S 2) c4495trl.values = true := by
  decide +kernel
theorem c4495trr_closed : every (GhostNGram.checkLocal c4495M c4495S 2) c4495trr.values = true := by
  decide +kernel
theorem c4495tr_closed : every (GhostNGram.checkLocal c4495M c4495S 2) c4495tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23008303575) c4495trl c4495trr (by decide +kernel) c4495trl_closed c4495trr_closed
theorem c4495t_closed : every (GhostNGram.checkLocal c4495M c4495S 2) c4495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271588265142) c4495tl c4495tr (by decide +kernel) c4495tl_closed c4495tr_closed
noncomputable def c4495 : VerifiedNonhalting4 := ⟨c4495M,
  GhostNGram.check_neverHalts c4495M c4495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4495t_closed)⟩
noncomputable def c4496M : Machine 4 := unpackMachine4 25388644677
noncomputable def c4496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f10fc4cfc00c03f030f0ffc
noncomputable def c4496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3fbffe0fcfcff
noncomputable def c4496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4496tl c4496tr
noncomputable def c4496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4496t⟩
theorem c4496tl_closed : every (GhostNGram.checkLocal c4496M c4496S 1) c4496tl.values = true := by
  decide +kernel
theorem c4496tr_closed : every (GhostNGram.checkLocal c4496M c4496S 1) c4496tr.values = true := by
  decide +kernel
theorem c4496t_closed : every (GhostNGram.checkLocal c4496M c4496S 1) c4496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4496tl c4496tr (by decide +kernel) c4496tl_closed c4496tr_closed
noncomputable def c4496 : VerifiedNonhalting4 := ⟨c4496M,
  GhostNGram.check_neverHalts c4496M c4496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4496t_closed)⟩
noncomputable def c4497M : Machine 4 := unpackMachine4 25391844677
noncomputable def c4497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f80f10fc7c3233f3cfc00c03f030f0ffc
noncomputable def c4497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ffffbc330fcccff
noncomputable def c4497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c4497tl c4497tr
noncomputable def c4497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4497t⟩
theorem c4497tl_closed : every (GhostNGram.checkLocal c4497M c4497S 1) c4497tl.values = true := by
  decide +kernel
theorem c4497tr_closed : every (GhostNGram.checkLocal c4497M c4497S 1) c4497tr.values = true := by
  decide +kernel
theorem c4497t_closed : every (GhostNGram.checkLocal c4497M c4497S 1) c4497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c4497tl c4497tr (by decide +kernel) c4497tl_closed c4497tr_closed
noncomputable def c4497 : VerifiedNonhalting4 := ⟨c4497M,
  GhostNGram.check_neverHalts c4497M c4497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4497t_closed)⟩
noncomputable def c4498M : Machine 4 := unpackMachine4 25398244677
noncomputable def c4498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fc3fffffbc3ef3f83f30fc4ffc03c4c3c00c03f033f3c32
noncomputable def c4498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4498t⟩
theorem c4498t_closed : every (GhostNGram.checkLocal c4498M c4498S 1) c4498t.values = true := by
  decide +kernel
noncomputable def c4498 : VerifiedNonhalting4 := ⟨c4498M,
  GhostNGram.check_neverHalts c4498M c4498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4498t_closed)⟩
noncomputable def c4499M : Machine 4 := unpackMachine4 25404644677
noncomputable def c4499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c43f1f0c8cfc00c03f030f0ffc
noncomputable def c4499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f333fcffe33fbcfe0ffbffe
noncomputable def c4499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4499tl c4499tr
noncomputable def c4499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4499t⟩
theorem c4499tl_closed : every (GhostNGram.checkLocal c4499M c4499S 1) c4499tl.values = true := by
  decide +kernel
theorem c4499tr_closed : every (GhostNGram.checkLocal c4499M c4499S 1) c4499tr.values = true := by
  decide +kernel
theorem c4499t_closed : every (GhostNGram.checkLocal c4499M c4499S 1) c4499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4499tl c4499tr (by decide +kernel) c4499tl_closed c4499tr_closed
noncomputable def c4499 : VerifiedNonhalting4 := ⟨c4499M,
  GhostNGram.check_neverHalts c4499M c4499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4499t_closed)⟩
noncomputable def c4500M : Machine 4 := unpackMachine4 25407844677
noncomputable def c4500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3fffffbc3ef3f83f30fc4ffc03c4c3c00c03f033f3c32
noncomputable def c4500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4500t⟩
theorem c4500t_closed : every (GhostNGram.checkLocal c4500M c4500S 1) c4500t.values = true := by
  decide +kernel
noncomputable def c4500 : VerifiedNonhalting4 := ⟨c4500M,
  GhostNGram.check_neverHalts c4500M c4500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4500t_closed)⟩
noncomputable def c4501M : Machine 4 := unpackMachine4 25430244677
noncomputable def c4501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f10fc4cfc00c0c3c3cf0ffc
noncomputable def c4501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffffceffcbc0ef3383f3
noncomputable def c4501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4501tl c4501tr
noncomputable def c4501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4501t⟩
theorem c4501tl_closed : every (GhostNGram.checkLocal c4501M c4501S 1) c4501tl.values = true := by
  decide +kernel
theorem c4501tr_closed : every (GhostNGram.checkLocal c4501M c4501S 1) c4501tr.values = true := by
  decide +kernel
theorem c4501t_closed : every (GhostNGram.checkLocal c4501M c4501S 1) c4501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4501tl c4501tr (by decide +kernel) c4501tl_closed c4501tr_closed
noncomputable def c4501 : VerifiedNonhalting4 := ⟨c4501M,
  GhostNGram.check_neverHalts c4501M c4501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4501t_closed)⟩
noncomputable def c4502M : Machine 4 := unpackMachine4 25436644677
noncomputable def c4502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cbff200cbc32fcc8ffc03c4f3c00c0c3c33f03f1
noncomputable def c4502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc0f30fcccfffc3bcce303bc0e3c3bfce
noncomputable def c4502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c4502tl c4502tr
noncomputable def c4502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4502t⟩
theorem c4502tl_closed : every (GhostNGram.checkLocal c4502M c4502S 1) c4502tl.values = true := by
  decide +kernel
theorem c4502tr_closed : every (GhostNGram.checkLocal c4502M c4502S 1) c4502tr.values = true := by
  decide +kernel
theorem c4502t_closed : every (GhostNGram.checkLocal c4502M c4502S 1) c4502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c4502tl c4502tr (by decide +kernel) c4502tl_closed c4502tr_closed
noncomputable def c4502 : VerifiedNonhalting4 := ⟨c4502M,
  GhostNGram.check_neverHalts c4502M c4502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4502t_closed)⟩
noncomputable def c4503M : Machine 4 := unpackMachine4 25439844677
noncomputable def c4503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf2ffc83f1f0cbf3233f0ffc00c0c3c3cf00f1
noncomputable def c4503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0fccc3ffc3bcceff38f3f
noncomputable def c4503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4503tl c4503tr
noncomputable def c4503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4503t⟩
theorem c4503tl_closed : every (GhostNGram.checkLocal c4503M c4503S 1) c4503tl.values = true := by
  decide +kernel
theorem c4503tr_closed : every (GhostNGram.checkLocal c4503M c4503S 1) c4503tr.values = true := by
  decide +kernel
theorem c4503t_closed : every (GhostNGram.checkLocal c4503M c4503S 1) c4503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4503tl c4503tr (by decide +kernel) c4503tl_closed c4503tr_closed
noncomputable def c4503 : VerifiedNonhalting4 := ⟨c4503M,
  GhostNGram.check_neverHalts c4503M c4503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4503t_closed)⟩
noncomputable def c4504M : Machine 4 := unpackMachine4 25452644677
noncomputable def c4504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffff83f3f3ffc3e0fc7c323ff003030f0cfc03c7cfe
noncomputable def c4504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4504t⟩
theorem c4504t_closed : every (GhostNGram.checkLocal c4504M c4504S 1) c4504t.values = true := by
  decide +kernel
noncomputable def c4504 : VerifiedNonhalting4 := ⟨c4504M,
  GhostNGram.check_neverHalts c4504M c4504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4504t_closed)⟩
noncomputable def c4505M : Machine 4 := unpackMachine4 25455844677
noncomputable def c4505tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffe03fccf0323c3f8f3fe0fff000f1000c0303c0cff00ff1
noncomputable def c4505tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3fff00ffc33ff0c3fcf0fffc3fcf3ff
noncomputable def c4505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c4505tl c4505tr
noncomputable def c4505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4505t⟩
theorem c4505tl_closed : every (GhostNGram.checkLocal c4505M c4505S 2) c4505tl.values = true := by
  decide +kernel
theorem c4505tr_closed : every (GhostNGram.checkLocal c4505M c4505S 2) c4505tr.values = true := by
  decide +kernel
theorem c4505t_closed : every (GhostNGram.checkLocal c4505M c4505S 2) c4505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c4505tl c4505tr (by decide +kernel) c4505tl_closed c4505tr_closed
noncomputable def c4505 : VerifiedNonhalting4 := ⟨c4505M,
  GhostNGram.check_neverHalts c4505M c4505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4505t_closed)⟩
noncomputable def c4506M : Machine 4 := unpackMachine4 25462244677
noncomputable def c4506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff0fffffef0fbcfe0fcc0f10fc4cfc00c0c3c3ff3c32
noncomputable def c4506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4506t⟩
theorem c4506t_closed : every (GhostNGram.checkLocal c4506M c4506S 1) c4506t.values = true := by
  decide +kernel
noncomputable def c4506 : VerifiedNonhalting4 := ⟨c4506M,
  GhostNGram.check_neverHalts c4506M c4506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4506t_closed)⟩
noncomputable def c4507M : Machine 4 := unpackMachine4 25468644677
noncomputable def c4507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc83f1f0c8ffc00c0c3c33f00f1
noncomputable def c4507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f333fcffe33fbcfe0ffbffe
noncomputable def c4507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4507tl c4507tr
noncomputable def c4507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4507t⟩
theorem c4507tl_closed : every (GhostNGram.checkLocal c4507M c4507S 1) c4507tl.values = true := by
  decide +kernel
theorem c4507tr_closed : every (GhostNGram.checkLocal c4507M c4507S 1) c4507tr.values = true := by
  decide +kernel
theorem c4507t_closed : every (GhostNGram.checkLocal c4507M c4507S 1) c4507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4507tl c4507tr (by decide +kernel) c4507tl_closed c4507tr_closed
noncomputable def c4507 : VerifiedNonhalting4 := ⟨c4507M,
  GhostNGram.check_neverHalts c4507M c4507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4507t_closed)⟩
noncomputable def c4508M : Machine 4 := unpackMachine4 25471844677
noncomputable def c4508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0fcfcfefff8cfff0c80f10fc4cfc00c0c3c3ff3c3e
noncomputable def c4508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4508t⟩
theorem c4508t_closed : every (GhostNGram.checkLocal c4508M c4508S 1) c4508t.values = true := by
  decide +kernel
noncomputable def c4508 : VerifiedNonhalting4 := ⟨c4508M,
  GhostNGram.check_neverHalts c4508M c4508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4508t_closed)⟩
noncomputable def c4509M : Machine 4 := unpackMachine4 25475044677
noncomputable def c4509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f333ffc3200c0c3c03c43f2
noncomputable def c4509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4509t⟩
theorem c4509t_closed : every (GhostNGram.checkLocal c4509M c4509S 1) c4509t.values = true := by
  decide +kernel
noncomputable def c4509 : VerifiedNonhalting4 := ⟨c4509M,
  GhostNGram.check_neverHalts c4509M c4509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4509t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
