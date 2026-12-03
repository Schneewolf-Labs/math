import SchneewolfMath.BusyBeaver.BB3Check

set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace SchneewolfMath.BusyBeaver

theorem first11_checked : checkFirst3 (true, .L, some 2) = true := by decide +kernel

end SchneewolfMath.BusyBeaver
