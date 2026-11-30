#!/usr/bin/env python3
"""Build the Whip formalisation one-pager (exactly 1 page, Letter)."""
from reportlab.lib.pagesizes import LETTER
from reportlab.lib import colors
from reportlab.lib.styles import ParagraphStyle
from reportlab.lib.enums import TA_LEFT, TA_CENTER
from reportlab.platypus import (SimpleDocTemplate, Paragraph, Spacer,
                                Table, TableStyle, KeepTogether)
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

pdfmetrics.registerFont(TTFont("DejaVu", "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf"))
pdfmetrics.registerFont(TTFont("DejaVu-Bold", "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf"))
pdfmetrics.registerFont(TTFont("DejaVuMono", "/usr/share/fonts/truetype/dejavu/DejaVuSansMono.ttf"))

OUT = "/home/hatch/workspace/dissertation-lean/whip/Whip-formalisation-one-pager.pdf"

NAVY = colors.HexColor("#1f3864")
LIGHT = colors.HexColor("#dce6f1")
MID = colors.HexColor("#f2f2f2")
RULE = colors.HexColor("#8ea4c4")

sTitle = ParagraphStyle("Title", fontName="Helvetica-Bold", fontSize=16,
                        leading=19, textColor=NAVY, alignment=TA_LEFT,
                        spaceAfter=2)
sSub = ParagraphStyle("Sub", fontName="Helvetica", fontSize=9.5, leading=12.5,
                      textColor=colors.HexColor("#333333"), spaceAfter=6)
sH = ParagraphStyle("H", fontName="Helvetica-Bold", fontSize=10.5, leading=13,
                    textColor=NAVY, spaceBefore=5, spaceAfter=3)
sBody = ParagraphStyle("Body", fontName="Helvetica", fontSize=9.5, leading=12.5,
                       spaceAfter=4)
sCell = ParagraphStyle("Cell", fontName="Helvetica", fontSize=8, leading=10.5)
sCellB = ParagraphStyle("CellB", fontName="Helvetica-Bold", fontSize=8,
                        leading=10.5, textColor=colors.white)
sNL = ParagraphStyle("NL", fontName="DejaVu", fontSize=8.5, leading=11.5)
sNLB = ParagraphStyle("NLB", fontName="DejaVu-Bold", fontSize=8.5,
                      leading=11.5, textColor=colors.white)
sLean = ParagraphStyle("Lean", fontName="DejaVuMono", fontSize=7.5, leading=10)
sMono = ParagraphStyle("Mono", fontName="Courier", fontSize=8.0, leading=10.5)
sFlow = ParagraphStyle("Flow", fontName="Helvetica", fontSize=9.5, leading=13,
                       alignment=TA_CENTER, textColor=NAVY, spaceAfter=3)
sFoot = ParagraphStyle("Foot", fontName="Helvetica-Oblique", fontSize=8,
                       leading=10.5, textColor=colors.HexColor("#555555"),
                       spaceBefore=6)

def P(t, st=sCell):
    return Paragraph(t, st)

rows = [
    [P("Paper statement", sCellB), P("Lean theorem", sCellB),
     P("What it says (plain English)", sCellB)],
    [P("<b>Lift preserves well-formedness</b> — App. A.2"),
     P("lift_preserves_wellFormed<br/>wf_lift_adapter", sMono),
     P("<i>lift</i> (Fig. 10) keeps every blame label consistent with "
       "provenance, under the label condition: sender is the wrapped host "
       "→ own label, otherwise †.")],
    [P("<b>Lower preserves well-formedness</b> — App. A.3"),
     P("lower_preserves_wellFormed<br/>wf_lower_adapter", sMono),
     P("<i>lower</i> keeps blame consistent, given the incoming message's "
       "blame labels are consistent in the process — the paper's A.3 "
       "argument, at process level.")],
    [P("<b>Spec / domain preserved</b> — App. A.4"),
     P("lift_pre, lift_post, lower_spec<br/>lift_dom, lower_dom", sMono),
     P("<i>lift</i>/<i>lower</i> do not change the contract predicates; a "
       "non-empty blame entry still has provenance recorded. The A.4(2) "
       "iff is not claimed (List model).")],
    [P("<b>Supporting: transport</b>"),
     P("blameConsistentAux_transport_<br/>pointwise<br/>procBC_transport, procBC_subset", sMono),
     P("Consistency derivations survive a state change that agrees on "
       "recorded provenance, and survive replacing one adapter in a "
       "process.")],
]

t = Table(rows, colWidths=[140, 172, 220], repeatRows=1)
t.setStyle(TableStyle([
    ("BACKGROUND", (0, 0), (-1, 0), NAVY),
    ("TEXTCOLOR", (0, 0), (-1, 0), colors.white),
    ("GRID", (0, 0), (-1, -1), 0.5, RULE),
    ("ROWBACKGROUNDS", (0, 1), (-1, -1), [colors.white, MID]),
    ("VALIGN", (0, 0), (-1, -1), "TOP"),
    ("LEFTPADDING", (0, 0), (-1, -1), 5),
    ("RIGHTPADDING", (0, 0), (-1, -1), 5),
    ("TOPPADDING", (0, 0), (-1, -1), 3),
    ("BOTTOMPADDING", (0, 0), (-1, -1), 3),
]))

# --- Main theorems, side by side: paper wording vs Lean statement ---
# Correct Blame is the paper's main theorem (§5, p. 36:21); A.5 is the
# preservation theorem it rests on. Lean text below is verbatim from
# Whip.lean (correctBlame, process_preserves_wellFormed).
side = [
    [P("Natural language — the paper", sNLB),
     P("Lean expression — Whip.lean", sNLB)],
    [P("<b>Correct Blame</b> (§5, p. 36:21). If well-formed "
       "P₁ = P₁[mon_l(σ₁, P₁a)] steps to "
       "P₂ = P₂[mon_l(σ₂, P₂a)] and "
       "errors<sub>σ₂</sub> = {le} ∪ errors<sub>σ₁</sub>, then: "
       "(1) if le = Pre(se, le′), then (a) a sending step ⇒ le′ = l, "
       "(b) a receiving step ⇒ le′ = †; (2) if le = Post(se, H<sub>l</sub>), "
       "then ∀ l ∈ H<sub>l</sub>, P₂ ⊩ blame l for se.", sNL),
     P("theorem correctBlame {σ₁ σ₂ : State}<br/>"
       "&nbsp;&nbsp;{le : LogEntry}<br/>"
       "&nbsp;&nbsp;(hwf : WellFormed σ₁) (hstep : Step σ₁ σ₂)<br/>"
       "&nbsp;&nbsp;(herr : σ₂.errors = le :: σ₁.errors)<br/>"
       "&nbsp;&nbsp;(hnew : le ∉ σ₁.errors) :<br/>"
       "&nbsp;&nbsp;(∀ se l, le = LogEntry.pre se l →<br/>"
       "&nbsp;&nbsp;&nbsp;&nbsp;l = σ₁.label ∨ l = Label.unknown) ∧<br/>"
       "&nbsp;&nbsp;(∀ se H, le = LogEntry.post se H →<br/>"
       "&nbsp;&nbsp;&nbsp;&nbsp;∀ l ∈ H, BlameConsistent σ₂ se l)", sLean)],
    [P("<b>Preservation</b> (App. A, Thm A.5). Well-formedness of a "
       "process is preserved as the process evolves: if P is well-formed "
       "and P steps to P′, then P′ is well-formed.", sNL),
     P("theorem process_preserves_wellFormed<br/>"
       "&nbsp;&nbsp;{P P′ : Proc}<br/>"
       "&nbsp;&nbsp;(hwf : WellFormedProc P)<br/>"
       "&nbsp;&nbsp;(hstep : ProcStep P P′) :<br/>"
       "&nbsp;&nbsp;WellFormedProc P′", sLean)],
]
side_t = Table(side, colWidths=[266, 266], repeatRows=1)
side_t.setStyle(TableStyle([
    ("BACKGROUND", (0, 0), (-1, 0), NAVY),
    ("TEXTCOLOR", (0, 0), (-1, 0), colors.white),
    ("GRID", (0, 0), (-1, -1), 0.5, RULE),
    ("ROWBACKGROUNDS", (0, 1), (-1, -1), [colors.white, MID]),
    ("VALIGN", (0, 0), (-1, -1), "TOP"),
    ("LEFTPADDING", (0, 0), (-1, -1), 5),
    ("RIGHTPADDING", (0, 0), (-1, -1), 5),
    ("TOPPADDING", (0, 0), (-1, -1), 4),
    ("BOTTOMPADDING", (0, 0), (-1, -1), 4),
]))

scope = Table(
    [[Paragraph(
        "<b>Scope / not yet formalised.</b> The confirmation map C (Fig. 8) is "
        "omitted from the adapter state, so <i>enhance</i> carries "
        "<font face=\"Courier\">idConf = false</font> and the Fig. 11 confirmation lines "
        "have no counterpart. Full structural congruence (App. A.2, Thm A.1) is not "
        "formalised — steps are proved in normal form, acting component at the left of "
        "the top-level parallel composition. The state-level "
        "<font face=\"Courier\">lower_preserves_wellFormed</font> still carries its "
        "<font face=\"Courier\">MsgWellFormed</font> hypothesis as a local special case; "
        "Thm A.5 does not depend on it. The rest of the dissertation is not formalised "
        "here: restricted privileges for DC-labels, and Clio.",
        ParagraphStyle("Scope", fontName="Helvetica", fontSize=8.5, leading=11.5))]],
    colWidths=[532])
scope.setStyle(TableStyle([
    ("BACKGROUND", (0, 0), (-1, -1), colors.HexColor("#fff8e6")),
    ("BOX", (0, 0), (-1, -1), 0.75, colors.HexColor("#d9a441")),
    ("LEFTPADDING", (0, 0), (-1, -1), 7),
    ("RIGHTPADDING", (0, 0), (-1, -1), 7),
    ("TOPPADDING", (0, 0), (-1, -1), 5),
    ("BOTTOMPADDING", (0, 0), (-1, -1), 5),
]))

story = [
    Paragraph("Whip in Lean 4 — What Is Formalised", sTitle),
    Paragraph(
        "Waye, Chong &amp; Dimoulas, “Whip: Higher-Order Contracts for Modern Services”, "
        "<i>Proc. ACM Program. Lang.</i> 1, ICFP, Art. 36 (Sept 2017); "
        "Ch. 2 / App. A of Waye, <i>Composable Enhancements for Gradual Assurances</i>, "
        "Harvard PhD dissertation, June 2017. &nbsp; Lean 4.10, file <font face=\"Courier\">"
        "Whip.lean</font> — no <font face=\"Courier\">sorry</font>; every theorem depends "
        "only on axiom <font face=\"Courier\">[propext]</font>.",
        sSub),
    t,
    Paragraph("The main theorems, side by side", sH),
    side_t,
    Paragraph("How it connects", sH),
    Paragraph(
        "<b>WellFormedProc P</b> &nbsp;→&nbsp; <b>ProcStep P P′</b> &nbsp;→&nbsp; "
        "<b>WellFormedProc P′</b> (A.5) &nbsp;→&nbsp; a new error logged by <i>lift</i> "
        "&nbsp;→&nbsp; <b>Correct Blame</b> conclusions in P′.",
        sFlow),
    Paragraph(
        "The chain runs on one idea: blame is consistent with provenance. "
        "<i>lift</i> and <i>lower</i> only ever introduce blame that can be traced back "
        "through provenance to the adapter that introduced the service — so a "
        "well-formed process can take any step, log an error, and the blame it assigns "
        "is still justified. The one place the paper's own proof is elliptical is "
        "<i>lower</i>: the sender's justification for a message's blame labels lives in "
        "the process, not in the receiver's local state, which is why blame consistency "
        "is defined at process level here.",
        sBody),
    Paragraph("Scope / not yet formalised", sH),
    scope,
    Paragraph(
        "File: <font face=\"Courier\">whip/Whip.lean</font> "
        "(2,083 lines). &nbsp; Check: <font face=\"Courier\">lean Whip.lean</font> "
        "(exit 0, no errors) and <font face=\"Courier\">#print axioms "
        "&lt;theorem&gt;</font> — e.g. <font face=\"Courier\">process_preserves_wellFormed</font> "
        "depends only on <font face=\"Courier\">[propext]</font>.",
        sFoot),
]

doc = SimpleDocTemplate(OUT, pagesize=LETTER,
                        leftMargin=40, rightMargin=40,
                        topMargin=30, bottomMargin=28,
                        title="Whip in Lean 4 — What Is Formalised",
                        author="Muse (for Lucas Waye)")
doc.build(story)
print("built", OUT)
