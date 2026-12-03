import SchneewolfMath.BusyBeaver.BB3Check

set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace SchneewolfMath.BusyBeaver

theorem first10_checked : checkFirst3 (true, .L, some 1) = true := by decide +kernel

end SchneewolfMath.BusyBeaver
