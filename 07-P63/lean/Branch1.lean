import Four
namespace Four
set_option maxRecDepth 60000
set_option maxHeartbeats 90000000
theorem first1 : go 23 1 0 2 3 7 8 8 (1 <<< 228) = false := by decide +kernel
#print axioms first1
end Four
