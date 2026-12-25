.DELETE_ON_ERROR:
all: Base.olean Exact.olean
Base.olean: Base.lean 
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Base.log 2>&1 || (cat Base.log; exit 1)
Order.olean: Order.lean 
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Order.log 2>&1 || (cat Order.log; exit 1)
Cuts.olean: Cuts.lean Order.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Cuts.log 2>&1 || (cat Cuts.log; exit 1)
Gap.olean: Gap.lean Cuts.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Gap.log 2>&1 || (cat Gap.log; exit 1)
Original.olean: Original.lean Gap.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Original.log 2>&1 || (cat Original.log; exit 1)
Finite.olean: Finite.lean Original.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Finite.log 2>&1 || (cat Finite.log; exit 1)
Prime.olean: Prime.lean Finite.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Prime.log 2>&1 || (cat Prime.log; exit 1)
Separation.olean: Separation.lean Prime.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Separation.log 2>&1 || (cat Separation.log; exit 1)
Surgery.olean: Surgery.lean Separation.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Surgery.log 2>&1 || (cat Surgery.log; exit 1)
Lift.olean: Lift.lean Surgery.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Lift.log 2>&1 || (cat Lift.log; exit 1)
Bands.olean: Bands.lean Lift.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Bands.log 2>&1 || (cat Bands.log; exit 1)
Pending.olean: Pending.lean Bands.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Pending.log 2>&1 || (cat Pending.log; exit 1)
Iteration.olean: Iteration.lean Pending.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Iteration.log 2>&1 || (cat Iteration.log; exit 1)
Boundary.olean: Boundary.lean Prime.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Boundary.log 2>&1 || (cat Boundary.log; exit 1)
Auxiliary.olean: Auxiliary.lean Boundary.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Auxiliary.log 2>&1 || (cat Auxiliary.log; exit 1)
Powers.olean: Powers.lean Auxiliary.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Powers.log 2>&1 || (cat Powers.log; exit 1)
Reflection.olean: Reflection.lean Finite.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Reflection.log 2>&1 || (cat Reflection.log; exit 1)
Seam.olean: Seam.lean Powers.olean Reflection.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Seam.log 2>&1 || (cat Seam.log; exit 1)
Regular.olean: Regular.lean Seam.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Regular.log 2>&1 || (cat Regular.log; exit 1)
Aligned.olean: Aligned.lean Regular.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Aligned.log 2>&1 || (cat Aligned.log; exit 1)
Support.olean: Support.lean Aligned.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Support.log 2>&1 || (cat Support.log; exit 1)
Initial.olean: Initial.lean Iteration.olean Support.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Initial.log 2>&1 || (cat Initial.log; exit 1)
Blocks.olean: Blocks.lean Initial.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Blocks.log 2>&1 || (cat Blocks.log; exit 1)
Templates.olean: Templates.lean Blocks.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Templates.log 2>&1 || (cat Templates.log; exit 1)
Corners.olean: Corners.lean Templates.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Corners.log 2>&1 || (cat Corners.log; exit 1)
CutsAt.olean: CutsAt.lean Corners.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > CutsAt.log 2>&1 || (cat CutsAt.log; exit 1)
Terminal.olean: Terminal.lean CutsAt.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Terminal.log 2>&1 || (cat Terminal.log; exit 1)
Links.olean: Links.lean Terminal.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Links.log 2>&1 || (cat Links.log; exit 1)
Collision.olean: Collision.lean Links.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Collision.log 2>&1 || (cat Collision.log; exit 1)
Marked.olean: Marked.lean Collision.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Marked.log 2>&1 || (cat Marked.log; exit 1)
Disjoint.olean: Disjoint.lean Marked.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Disjoint.log 2>&1 || (cat Disjoint.log; exit 1)
Same.olean: Same.lean Disjoint.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Same.log 2>&1 || (cat Same.log; exit 1)
Locate.olean: Locate.lean Same.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Locate.log 2>&1 || (cat Locate.log; exit 1)
Jobs.olean: Jobs.lean Locate.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Jobs.log 2>&1 || (cat Jobs.log; exit 1)
Queue.olean: Queue.lean Jobs.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Queue.log 2>&1 || (cat Queue.log; exit 1)
Stage.olean: Stage.lean Queue.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Stage.log 2>&1 || (cat Stage.log; exit 1)
Slices.olean: Slices.lean Stage.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Slices.log 2>&1 || (cat Slices.log; exit 1)
Live.olean: Live.lean Slices.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Live.log 2>&1 || (cat Live.log; exit 1)
PiecesAt.olean: PiecesAt.lean Live.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > PiecesAt.log 2>&1 || (cat PiecesAt.log; exit 1)
CutOrder.olean: CutOrder.lean PiecesAt.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > CutOrder.log 2>&1 || (cat CutOrder.log; exit 1)
Nest.olean: Nest.lean CutOrder.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Nest.log 2>&1 || (cat Nest.log; exit 1)
Odd.olean: Odd.lean Nest.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Odd.log 2>&1 || (cat Odd.log; exit 1)
Corrected.olean: Corrected.lean Odd.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Corrected.log 2>&1 || (cat Corrected.log; exit 1)
Terminals.olean: Terminals.lean Odd.olean Lift.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Terminals.log 2>&1 || (cat Terminals.log; exit 1)
Protected.olean: Protected.lean Terminals.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Protected.log 2>&1 || (cat Protected.log; exit 1)
Refute.olean: Refute.lean Protected.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Refute.log 2>&1 || (cat Refute.log; exit 1)
RunWords.olean: RunWords.lean Lift.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > RunWords.log 2>&1 || (cat RunWords.log; exit 1)
Round.olean: Round.lean 
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Round.log 2>&1 || (cat Round.log; exit 1)
Connect.olean: Connect.lean Bands.olean Round.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Connect.log 2>&1 || (cat Connect.log; exit 1)
Multiplicity.olean: Multiplicity.lean Surgery.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Multiplicity.log 2>&1 || (cat Multiplicity.log; exit 1)
Correct.olean: Correct.lean Connect.olean Multiplicity.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Correct.log 2>&1 || (cat Correct.log; exit 1)
Switch.olean: Switch.lean Correct.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Switch.log 2>&1 || (cat Switch.log; exit 1)
Check.olean: Check.lean Switch.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Check.log 2>&1 || (cat Check.log; exit 1)
Forward.olean: Forward.lean Check.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Forward.log 2>&1 || (cat Forward.log; exit 1)
Chunk.olean: Chunk.lean Forward.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Chunk.log 2>&1 || (cat Chunk.log; exit 1)
Cycle.olean: Cycle.lean Chunk.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Cycle.log 2>&1 || (cat Cycle.log; exit 1)
Attachment.olean: Attachment.lean Switch.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Attachment.log 2>&1 || (cat Attachment.log; exit 1)
Locked.olean: Locked.lean Attachment.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Locked.log 2>&1 || (cat Locked.log; exit 1)
Rigid.olean: Rigid.lean Locked.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Rigid.log 2>&1 || (cat Rigid.log; exit 1)
Project.olean: Project.lean Correct.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Project.log 2>&1 || (cat Project.log; exit 1)
Radial.olean: Radial.lean Project.olean Check.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Radial.log 2>&1 || (cat Radial.log; exit 1)
Matrix.olean: Matrix.lean Radial.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Matrix.log 2>&1 || (cat Matrix.log; exit 1)
Words.olean: Words.lean Matrix.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Words.log 2>&1 || (cat Words.log; exit 1)
Rows.olean: Rows.lean Words.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Rows.log 2>&1 || (cat Rows.log; exit 1)
Cover.olean: Cover.lean Rows.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Cover.log 2>&1 || (cat Cover.log; exit 1)
Narrow.olean: Narrow.lean Cover.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Narrow.log 2>&1 || (cat Narrow.log; exit 1)
Forced.olean: Forced.lean Narrow.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Forced.log 2>&1 || (cat Forced.log; exit 1)
Degree.olean: Degree.lean Forced.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Degree.log 2>&1 || (cat Degree.log; exit 1)
Incidence.olean: Incidence.lean Degree.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Incidence.log 2>&1 || (cat Incidence.log; exit 1)
Moments.olean: Moments.lean Incidence.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Moments.log 2>&1 || (cat Moments.log; exit 1)
GapBound.olean: GapBound.lean Moments.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > GapBound.log 2>&1 || (cat GapBound.log; exit 1)
Ladder.olean: Ladder.lean GapBound.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Ladder.log 2>&1 || (cat Ladder.log; exit 1)
Reserve.olean: Reserve.lean Narrow.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Reserve.log 2>&1 || (cat Reserve.log; exit 1)
Eliminate.olean: Eliminate.lean Ladder.olean Reserve.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Eliminate.log 2>&1 || (cat Eliminate.log; exit 1)
Quotient.olean: Quotient.lean Eliminate.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Quotient.log 2>&1 || (cat Quotient.log; exit 1)
Matching.olean: Matching.lean Quotient.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Matching.log 2>&1 || (cat Matching.log; exit 1)
Exist.olean: Exist.lean Narrow.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Exist.log 2>&1 || (cat Exist.log; exit 1)
Tight.olean: Tight.lean Reserve.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Tight.log 2>&1 || (cat Tight.log; exit 1)
Return.olean: Return.lean Tight.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Return.log 2>&1 || (cat Return.log; exit 1)
Rank.olean: Rank.lean Exist.olean Return.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Rank.log 2>&1 || (cat Rank.log; exit 1)
Local.olean: Local.lean Rank.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Local.log 2>&1 || (cat Local.log; exit 1)
Optimal.olean: Optimal.lean Local.olean Degree.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Optimal.log 2>&1 || (cat Optimal.log; exit 1)
Compress.olean: Compress.lean Optimal.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Compress.log 2>&1 || (cat Compress.log; exit 1)
Shortest.olean: Shortest.lean Compress.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Shortest.log 2>&1 || (cat Shortest.log; exit 1)
Universal.olean: Universal.lean Matching.olean Shortest.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Universal.log 2>&1 || (cat Universal.log; exit 1)
Islands.olean: Islands.lean Universal.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Islands.log 2>&1 || (cat Islands.log; exit 1)
Exchange.olean: Exchange.lean Islands.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Exchange.log 2>&1 || (cat Exchange.log; exit 1)
Ports.olean: Ports.lean Exchange.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Ports.log 2>&1 || (cat Ports.log; exit 1)
Bypass.olean: Bypass.lean Ports.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Bypass.log 2>&1 || (cat Bypass.log; exit 1)
Shortcut.olean: Shortcut.lean Bypass.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Shortcut.log 2>&1 || (cat Shortcut.log; exit 1)
ForwardBlock.olean: ForwardBlock.lean 
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > ForwardBlock.log 2>&1 || (cat ForwardBlock.log; exit 1)
Frontier.olean: Frontier.lean Shortcut.olean Attachment.olean ForwardBlock.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Frontier.log 2>&1 || (cat Frontier.log; exit 1)
Splice.olean: Splice.lean Shortcut.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Splice.log 2>&1 || (cat Splice.log; exit 1)
Routes.olean: Routes.lean Frontier.olean Splice.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Routes.log 2>&1 || (cat Routes.log; exit 1)
Orders.olean: Orders.lean Narrow.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Orders.log 2>&1 || (cat Orders.log; exit 1)
QuotientOrder.olean: QuotientOrder.lean Orders.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > QuotientOrder.log 2>&1 || (cat QuotientOrder.log; exit 1)
SeparationOdd.olean: SeparationOdd.lean Narrow.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > SeparationOdd.log 2>&1 || (cat SeparationOdd.log; exit 1)
AuditBase.olean: AuditBase.lean Corrected.olean Refute.olean RunWords.olean Cycle.olean Rigid.olean Terminals.olean Frontier.olean Routes.olean QuotientOrder.olean SeparationOdd.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > AuditBase.log 2>&1 || (cat AuditBase.log; exit 1)
Dispatch.olean: Dispatch.lean AuditBase.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Dispatch.log 2>&1 || (cat Dispatch.log; exit 1)
ZoneFacts.olean: ZoneFacts.lean Dispatch.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > ZoneFacts.log 2>&1 || (cat ZoneFacts.log; exit 1)
PivotClose.olean: PivotClose.lean ZoneFacts.olean Narrow.olean Ladder.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > PivotClose.log 2>&1 || (cat PivotClose.log; exit 1)
SpacedWords.olean: SpacedWords.lean Nest.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > SpacedWords.log 2>&1 || (cat SpacedWords.log; exit 1)
FineRepair.olean: FineRepair.lean SpacedWords.olean Odd.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > FineRepair.log 2>&1 || (cat FineRepair.log; exit 1)
FinePivot.olean: FinePivot.lean PivotClose.olean FineRepair.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > FinePivot.log 2>&1 || (cat FinePivot.log; exit 1)
RunOrder.olean: RunOrder.lean 
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > RunOrder.log 2>&1 || (cat RunOrder.log; exit 1)
B002.olean: B002.lean 
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > B002.log 2>&1 || (cat B002.log; exit 1)
B027.olean: B027.lean 
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > B027.log 2>&1 || (cat B027.log; exit 1)
B035.olean: B035.lean 
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > B035.log 2>&1 || (cat B035.log; exit 1)
RunBridge.olean: RunBridge.lean Dispatch.olean RunOrder.olean B002.olean B027.olean B035.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > RunBridge.log 2>&1 || (cat RunBridge.log; exit 1)
BoardData.olean: BoardData.lean Dispatch.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > BoardData.log 2>&1 || (cat BoardData.log; exit 1)
Telescope.olean: Telescope.lean BoardData.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Telescope.log 2>&1 || (cat Telescope.log; exit 1)
Skeleton.olean: Skeleton.lean Telescope.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Skeleton.log 2>&1 || (cat Skeleton.log; exit 1)
Words4.olean: Words4.lean RunBridge.olean ZoneFacts.olean Skeleton.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Words4.log 2>&1 || (cat Words4.log; exit 1)
Edges4.olean: Edges4.lean Words4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Edges4.log 2>&1 || (cat Edges4.log; exit 1)
Fam4.olean: Fam4.lean Edges4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fam4.log 2>&1 || (cat Fam4.log; exit 1)
Leg0.olean: Leg0.lean Fam4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Leg0.log 2>&1 || (cat Leg0.log; exit 1)
Leg1.olean: Leg1.lean Fam4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Leg1.log 2>&1 || (cat Leg1.log; exit 1)
Leg2.olean: Leg2.lean Fam4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Leg2.log 2>&1 || (cat Leg2.log; exit 1)
Leg3.olean: Leg3.lean Fam4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Leg3.log 2>&1 || (cat Leg3.log; exit 1)
Leg4.olean: Leg4.lean Fam4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Leg4.log 2>&1 || (cat Leg4.log; exit 1)
Leg5.olean: Leg5.lean Fam4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Leg5.log 2>&1 || (cat Leg5.log; exit 1)
Chains4.olean: Chains4.lean Leg0.olean Leg1.olean Leg2.olean Leg3.olean Leg4.olean Leg5.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Chains4.log 2>&1 || (cat Chains4.log; exit 1)
Place4.olean: Place4.lean Chains4.olean PivotClose.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Place4.log 2>&1 || (cat Place4.log; exit 1)
Tops4.olean: Tops4.lean Place4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Tops4.log 2>&1 || (cat Tops4.log; exit 1)
Tracked.olean: Tracked.lean ZoneFacts.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Tracked.log 2>&1 || (cat Tracked.log; exit 1)
RunLetters.olean: RunLetters.lean RunBridge.olean BoardData.olean ZoneFacts.olean Tracked.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > RunLetters.log 2>&1 || (cat RunLetters.log; exit 1)
First.olean: First.lean Tracked.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > First.log 2>&1 || (cat First.log; exit 1)
Ring.olean: Ring.lean RunLetters.olean First.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Ring.log 2>&1 || (cat Ring.log; exit 1)
ExWords.olean: ExWords.lean Ring.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > ExWords.log 2>&1 || (cat ExWords.log; exit 1)
ExceptionalTrace.olean: ExceptionalTrace.lean ExWords.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > ExceptionalTrace.log 2>&1 || (cat ExceptionalTrace.log; exit 1)
Exc4.olean: Exc4.lean Tops4.olean ExceptionalTrace.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Exc4.log 2>&1 || (cat Exc4.log; exit 1)
Bound4.olean: Bound4.lean Exc4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Bound4.log 2>&1 || (cat Bound4.log; exit 1)
Deficit4.olean: Deficit4.lean Bound4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Deficit4.log 2>&1 || (cat Deficit4.log; exit 1)
Deficit5.olean: Deficit5.lean Deficit4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Deficit5.log 2>&1 || (cat Deficit5.log; exit 1)
Cu4.olean: Cu4.lean Chains4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Cu4.log 2>&1 || (cat Cu4.log; exit 1)
Ord0.olean: Ord0.lean Cu4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Ord0.log 2>&1 || (cat Ord0.log; exit 1)
Ord1.olean: Ord1.lean Cu4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Ord1.log 2>&1 || (cat Ord1.log; exit 1)
Ord2.olean: Ord2.lean Cu4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Ord2.log 2>&1 || (cat Ord2.log; exit 1)
Ord3.olean: Ord3.lean Cu4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Ord3.log 2>&1 || (cat Ord3.log; exit 1)
Walk4.olean: Walk4.lean Ord0.olean Ord1.olean Ord2.olean Ord3.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Walk4.log 2>&1 || (cat Walk4.log; exit 1)
Uni0.olean: Uni0.lean Cu4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Uni0.log 2>&1 || (cat Uni0.log; exit 1)
Uni1.olean: Uni1.lean Cu4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Uni1.log 2>&1 || (cat Uni1.log; exit 1)
Uni2.olean: Uni2.lean Cu4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Uni2.log 2>&1 || (cat Uni2.log; exit 1)
Uni3.olean: Uni3.lean Cu4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Uni3.log 2>&1 || (cat Uni3.log; exit 1)
Disp4.olean: Disp4.lean Walk4.olean Uni0.olean Uni1.olean Uni2.olean Uni3.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Disp4.log 2>&1 || (cat Disp4.log; exit 1)
Facts4.olean: Facts4.lean Deficit5.olean Disp4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Facts4.log 2>&1 || (cat Facts4.log; exit 1)
ThirdEdges.olean: ThirdEdges.lean FinePivot.olean Facts4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > ThirdEdges.log 2>&1 || (cat ThirdEdges.log; exit 1)
FineTrace.olean: FineTrace.lean First.olean FineRepair.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > FineTrace.log 2>&1 || (cat FineTrace.log; exit 1)
FineExc.olean: FineExc.lean FineTrace.olean Exc4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > FineExc.log 2>&1 || (cat FineExc.log; exit 1)
Route.olean: Route.lean 
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Route.log 2>&1 || (cat Route.log; exit 1)
Wheel.olean: Wheel.lean Route.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Wheel.log 2>&1 || (cat Wheel.log; exit 1)
Weight.olean: Weight.lean Wheel.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Weight.log 2>&1 || (cat Weight.log; exit 1)
BlockPath.olean: BlockPath.lean Weight.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > BlockPath.log 2>&1 || (cat BlockPath.log; exit 1)
CornerTour.olean: CornerTour.lean BlockPath.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > CornerTour.log 2>&1 || (cat CornerTour.log; exit 1)
Totals.olean: Totals.lean Weight.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Totals.log 2>&1 || (cat Totals.log; exit 1)
PropertyS.olean: PropertyS.lean FineRepair.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > PropertyS.log 2>&1 || (cat PropertyS.log; exit 1)
BinaryBridge.olean: BinaryBridge.lean PropertyS.olean CornerTour.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > BinaryBridge.log 2>&1 || (cat BinaryBridge.log; exit 1)
Projection.olean: Projection.lean BinaryBridge.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Projection.log 2>&1 || (cat Projection.log; exit 1)
DoubleCount.olean: DoubleCount.lean Totals.olean Projection.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > DoubleCount.log 2>&1 || (cat DoubleCount.log; exit 1)
Fixed.olean: Fixed.lean DoubleCount.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fixed.log 2>&1 || (cat Fixed.log; exit 1)
Parity.olean: Parity.lean Fixed.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Parity.log 2>&1 || (cat Parity.log; exit 1)
EvenAlphabet.olean: EvenAlphabet.lean Projection.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > EvenAlphabet.log 2>&1 || (cat EvenAlphabet.log; exit 1)
Alphabets.olean: Alphabets.lean EvenAlphabet.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Alphabets.log 2>&1 || (cat Alphabets.log; exit 1)
Necklaces.olean: Necklaces.lean Parity.olean Alphabets.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Necklaces.log 2>&1 || (cat Necklaces.log; exit 1)
Literal.olean: Literal.lean Necklaces.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Literal.log 2>&1 || (cat Literal.log; exit 1)
Interface.olean: Interface.lean Literal.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Interface.log 2>&1 || (cat Interface.log; exit 1)
Mixed.olean: Mixed.lean CornerTour.olean Interface.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Mixed.log 2>&1 || (cat Mixed.log; exit 1)
Threshold.olean: Threshold.lean Mixed.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Threshold.log 2>&1 || (cat Threshold.log; exit 1)
Unified.olean: Unified.lean Threshold.olean Totals.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Unified.log 2>&1 || (cat Unified.log; exit 1)
AlphabetApp.olean: AlphabetApp.lean Unified.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > AlphabetApp.log 2>&1 || (cat AlphabetApp.log; exit 1)
PivotFive.olean: PivotFive.lean PivotClose.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > PivotFive.log 2>&1 || (cat PivotFive.log; exit 1)
BandApp.olean: BandApp.lean Unified.olean AlphabetApp.olean FinePivot.olean PivotFive.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > BandApp.log 2>&1 || (cat BandApp.log; exit 1)
Dir4.olean: Dir4.lean Facts4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Dir4.log 2>&1 || (cat Dir4.log; exit 1)
Link4.olean: Link4.lean Dir4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Link4.log 2>&1 || (cat Link4.log; exit 1)
RunCrit.olean: RunCrit.lean ZoneFacts.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > RunCrit.log 2>&1 || (cat RunCrit.log; exit 1)
RunCuts.olean: RunCuts.lean RunCrit.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > RunCuts.log 2>&1 || (cat RunCuts.log; exit 1)
ZoneRing.olean: ZoneRing.lean RunCuts.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > ZoneRing.log 2>&1 || (cat ZoneRing.log; exit 1)
Cab4.olean: Cab4.lean Dir4.olean ZoneRing.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Cab4.log 2>&1 || (cat Cab4.log; exit 1)
Join4.olean: Join4.lean Link4.olean Cab4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Join4.log 2>&1 || (cat Join4.log; exit 1)
Theorem4.olean: Theorem4.lean Join4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Theorem4.log 2>&1 || (cat Theorem4.log; exit 1)
ThirdBand.olean: ThirdBand.lean ThirdEdges.olean FineExc.olean BandApp.olean Theorem4.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > ThirdBand.log 2>&1 || (cat ThirdBand.log; exit 1)
FineCert.olean: FineCert.lean Cycle.olean FinePivot.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > FineCert.log 2>&1 || (cat FineCert.log; exit 1)
Fine7Data.olean: Fine7Data.lean FineCert.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine7Data.log 2>&1 || (cat Fine7Data.log; exit 1)
Fine7P0.olean: Fine7P0.lean Fine7Data.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine7P0.log 2>&1 || (cat Fine7P0.log; exit 1)
Fine7.olean: Fine7.lean Fine7P0.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine7.log 2>&1 || (cat Fine7.log; exit 1)
Fine9Data.olean: Fine9Data.lean FineCert.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine9Data.log 2>&1 || (cat Fine9Data.log; exit 1)
Fine9P0.olean: Fine9P0.lean Fine9Data.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine9P0.log 2>&1 || (cat Fine9P0.log; exit 1)
Fine9.olean: Fine9.lean Fine9P0.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine9.log 2>&1 || (cat Fine9.log; exit 1)
Fine11Data.olean: Fine11Data.lean FineCert.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine11Data.log 2>&1 || (cat Fine11Data.log; exit 1)
Fine11P0.olean: Fine11P0.lean Fine11Data.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine11P0.log 2>&1 || (cat Fine11P0.log; exit 1)
Fine11.olean: Fine11.lean Fine11P0.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine11.log 2>&1 || (cat Fine11.log; exit 1)
Fine13Data.olean: Fine13Data.lean FineCert.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine13Data.log 2>&1 || (cat Fine13Data.log; exit 1)
Fine13P0.olean: Fine13P0.lean Fine13Data.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine13P0.log 2>&1 || (cat Fine13P0.log; exit 1)
Fine13P1.olean: Fine13P1.lean Fine13Data.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine13P1.log 2>&1 || (cat Fine13P1.log; exit 1)
Fine13P2.olean: Fine13P2.lean Fine13Data.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine13P2.log 2>&1 || (cat Fine13P2.log; exit 1)
Fine13P3.olean: Fine13P3.lean Fine13Data.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine13P3.log 2>&1 || (cat Fine13P3.log; exit 1)
Fine13.olean: Fine13.lean Fine13P0.olean Fine13P1.olean Fine13P2.olean Fine13P3.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine13.log 2>&1 || (cat Fine13.log; exit 1)
Fine15Data.olean: Fine15Data.lean FineCert.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine15Data.log 2>&1 || (cat Fine15Data.log; exit 1)
Fine15P0.olean: Fine15P0.lean Fine15Data.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine15P0.log 2>&1 || (cat Fine15P0.log; exit 1)
Fine15P1.olean: Fine15P1.lean Fine15Data.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine15P1.log 2>&1 || (cat Fine15P1.log; exit 1)
Fine15P2.olean: Fine15P2.lean Fine15Data.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine15P2.log 2>&1 || (cat Fine15P2.log; exit 1)
Fine15P3.olean: Fine15P3.lean Fine15Data.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine15P3.log 2>&1 || (cat Fine15P3.log; exit 1)
Fine15P4.olean: Fine15P4.lean Fine15Data.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine15P4.log 2>&1 || (cat Fine15P4.log; exit 1)
Fine15P5.olean: Fine15P5.lean Fine15Data.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine15P5.log 2>&1 || (cat Fine15P5.log; exit 1)
Fine15P6.olean: Fine15P6.lean Fine15Data.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine15P6.log 2>&1 || (cat Fine15P6.log; exit 1)
Fine15P7.olean: Fine15P7.lean Fine15Data.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine15P7.log 2>&1 || (cat Fine15P7.log; exit 1)
Fine15P8.olean: Fine15P8.lean Fine15Data.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine15P8.log 2>&1 || (cat Fine15P8.log; exit 1)
Fine15P9.olean: Fine15P9.lean Fine15Data.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine15P9.log 2>&1 || (cat Fine15P9.log; exit 1)
Fine15P10.olean: Fine15P10.lean Fine15Data.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine15P10.log 2>&1 || (cat Fine15P10.log; exit 1)
Fine15P11.olean: Fine15P11.lean Fine15Data.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine15P11.log 2>&1 || (cat Fine15P11.log; exit 1)
Fine15P12.olean: Fine15P12.lean Fine15Data.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine15P12.log 2>&1 || (cat Fine15P12.log; exit 1)
Fine15P13.olean: Fine15P13.lean Fine15Data.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine15P13.log 2>&1 || (cat Fine15P13.log; exit 1)
Fine15P14.olean: Fine15P14.lean Fine15Data.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine15P14.log 2>&1 || (cat Fine15P14.log; exit 1)
Fine15P15.olean: Fine15P15.lean Fine15Data.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine15P15.log 2>&1 || (cat Fine15P15.log; exit 1)
Fine15P16.olean: Fine15P16.lean Fine15Data.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine15P16.log 2>&1 || (cat Fine15P16.log; exit 1)
Fine15P17.olean: Fine15P17.lean Fine15Data.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine15P17.log 2>&1 || (cat Fine15P17.log; exit 1)
Fine15.olean: Fine15.lean Fine15P0.olean Fine15P1.olean Fine15P2.olean Fine15P3.olean Fine15P4.olean Fine15P5.olean Fine15P6.olean Fine15P7.olean Fine15P8.olean Fine15P9.olean Fine15P10.olean Fine15P11.olean Fine15P12.olean Fine15P13.olean Fine15P14.olean Fine15P15.olean Fine15P16.olean Fine15P17.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Fine15.log 2>&1 || (cat Fine15.log; exit 1)
SmallThird.olean: SmallThird.lean ThirdBand.olean Fine7.olean Fine9.olean Fine11.olean Fine13.olean Fine15.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > SmallThird.log 2>&1 || (cat SmallThird.log; exit 1)
CornerCriterion.olean: CornerCriterion.lean Interface.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > CornerCriterion.log 2>&1 || (cat CornerCriterion.log; exit 1)
Exact.olean: Exact.lean SmallThird.olean CornerCriterion.olean
	@lean -j1 -s65536 -DwarningAsError=true -o $@ $< > Exact.log 2>&1 || (cat Exact.log; exit 1)
