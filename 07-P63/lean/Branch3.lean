import Four
namespace Four
set_option maxRecDepth 60000
set_option maxHeartbeats 90000000
theorem first3 : go 23 3 1 2 0 8 8 7 (1 <<< 228) = false := by decide +kernel
#print axioms first3
end Four
