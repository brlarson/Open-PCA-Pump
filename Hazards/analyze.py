"""The pump's hazard analyses, from its error model.

    python3 Hazards/analyze.py            write Hazards/README.md
    python3 Hazards/analyze.py --check    say whether Hazards/README.md is what it would write

It reads iPCA_Error_Model.sysml:  failures, what follows from them, and hazards, joined by causations
that suffice Alone or only Together.  From them it derives a functional hazard assessment (FHA), a
failure modes and effects analysis (FMEA) and a fault tree with its minimal cut sets for each hazard
(FTA).  It needs only Python 3.  It does not check the SysML, which Syside does (`syside check .`), and
it stops at anything in the model's second half that it can't read, rather than pass over it.

What it checks:
  - each failure leads to something, or is said to lead to no hazard;  each consequence has a cause
    and an effect;  no effect causes itself;
  - what the pump is said to do about a failure is what Alarm_Thread's transitions do when told of it
    (iPCA_Safety.sysml):  a send to stop_pumping_completely, to pump_at_KVO_rate, or neither;
  - each theorem named is in Lean/;
  - the minimal cut sets of up to three failures are those found another way, by trying every set of
    up to three failures.
"""
import itertools
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MODEL = ROOT / "iPCA_Error_Model.sysml"
OUT = ROOT / "Hazards" / "README.md"
NO_HAZARD = {"screen_dead", "failure_light_dead", "patient_presses_too_soon"}  # their docs say why


def fail(why):
    sys.exit(f"analyze: {why}")


# --- the model

def tidy(doc):
    return re.sub(r"\s+", " ", re.sub(r"\n\s*\*", "\n", doc)).strip()


def feature(body, name):
    m = re.search(rf":>> {name} =\s*(.*?);", body, re.S)
    if not m:
        return []
    v = re.sub(r"\s+", "", m[1]) if '"' not in m[1] else m[1].strip()
    if '"' in v:
        return re.findall(r'"([^"]*)"', v)
    return v.strip("()").split(",")


def read():
    text = MODEL.read_text()
    text = text[text.index("  // the pump's errors\n"):]
    events, gates = {}, []
    body = re.sub(r"(?m)^\s*//.*\n", "", text[text.index("\n") + 1:])
    body, n = re.subn(r"^\s*occurrence def Pump_Errors \{\s*doc\s*/\*.*?\*/\s*ref part pump :.*?\}\n", "", body,
                      count=1, flags=re.S)
    if n != 1:
        fail("no Pump_Errors, with its doc and its pump")
    occurrence = re.compile(r"\s*occurrence (\w+) : (\w+) \{\s*doc\s*/\*(.*?)\*/(.*?)\}(?=\n)", re.S)
    alone = re.compile(r"\s*connection : Alone\s+connect (\w+) to (\w+);")
    together = re.compile(r"\s*connection : Together\s+connect \((\w+),\s*(\w+),\s*(\w+)\);")
    at = 0
    while body[at:].split() != ["}", "}"]:  # Pump_Errors' end, and the package's
        if m := occurrence.match(body, at):
            name, kind, doc, rest = m.groups()
            left = re.sub(r"(ref|attribute) :>> \w+ =.*?;", "", rest, flags=re.S).strip()
            if left or name in events or kind not in ("Failure", "Human_Error", "Consequence", "Hazard"):
                fail(f"can't read {name}: {left or kind}")
            events[name] = {"kind": kind, "doc": tidy(doc),
                            **{f: feature(rest, f) for f in ("component", "found_at", "response", "proof",
                                                             "function", "condition", "harm", "severity")}}
        elif m := alone.match(body, at):
            gates.append(((m[1],), m[2]))
        elif m := together.match(body, at):
            gates.append(((m[1], m[2]), m[3]))
        else:
            fail(f"can't read {body[at:at + 120].strip()!r}")
        at = m.end()
    for causes, effect in gates:
        for n in (*causes, effect):
            if n not in events:
                fail(f"no event {n}")
    return events, gates


events, gates = read()
basic = [n for n, e in events.items() if e["kind"] in ("Failure", "Human_Error")]
order = {n: i for i, n in enumerate(events)}
hazards = [n for n, e in events.items() if e["kind"] == "Hazard"]
into = {n: [c for c, x in gates if x == n] for n in events}


# --- checks

def check_shape():
    causing = {c for cs, _ in gates for c in cs}
    for n, e in events.items():
        if n in basic and into[n]:
            fail(f"{n} is a failure, and has a cause")
        if n not in basic and not into[n]:
            fail(f"{n} has no cause")
        if e["kind"] == "Hazard":
            continue
        if (n in causing) == (n in NO_HAZARD):
            fail(f"{n} causes nothing, or is listed as causing nothing and does")
    if len(set(gates)) != len(gates):
        fail("a causation is given twice")


def check_responses():
    """response is the most that Alarm_Thread does on the ports it is told at;  what it does only if it
    is pumping, a failure that comes before the infusion may leave out"""
    safety = (ROOT / "iPCA_Safety.sysml").read_text()
    thread = safety[safety.index("whitebox part def 'Alarm_Thread.i'"):safety.index("part def Alarm_Signal_Thread")]
    does, if_pumping = {}, set()
    for t in re.split(r"\n\s+transition ", thread)[1:]:
        ports = re.findall(r"if Arrived\((\w+)\)", t)
        does.update({p: 2 if "via stop_pumping_completely" in t else 1 if "via pump_at_KVO_rate" in t else 0
                     for p in ports})
        if re.search(r"if pumping_mode\.itm\.value != iPCA_Types::PumpingMode::Off \{ send .* via pump_at_KVO_rate", t):
            if_pumping.update(ports)
    checked = 0
    for n in basic:
        ports = [p.split(".")[-1] for p in events[n]["found_at"] if ".alarm_thr." in p]
        if not ports or events[n]["response"] == ["Response::Refuses"]:
            continue
        for p in ports:
            if p not in does:
                fail(f"{n}: Alarm_Thread has no transition on {p}")
        said = {"Response::Stops": 2, "Response::Slows": 1, "Response::Warns": 0}[events[n]["response"][0]]
        if max(does[p] for p in ports) != said and not (said == 0 and set(ports) <= if_pumping):
            fail(f"{n}: the model says {events[n]['response'][0]}, Alarm_Thread otherwise")
        checked += 1
    return checked


def check_theorems():
    names = sorted({p for n in basic for p in events[n]["proof"]})
    for name in names:
        file, theorem = name.split(".", 1)
        path = ROOT / "Lean" / f"{file}.lean"
        if not path.exists() or not re.search(rf"(?m)^(theorem|def|lemma) {re.escape(theorem)}\b", path.read_text()):
            fail(f"no theorem {name}")
    return len(names)


# --- minimal cut sets

def minimal(sets):
    out = []
    for s in sorted(set(sets), key=lambda s: (len(s), sorted(order[n] for n in s))):
        if not any(o <= s for o in out):
            out.append(s)
    return out


cuts = {}


def cut(n, above=()):
    if n in above:
        fail(f"{n} causes itself")
    if n not in cuts:
        cuts[n] = [frozenset([n])] if n in basic else minimal(
            frozenset().union(*pick) for causes in into[n]
            for pick in itertools.product(*(cut(c, (*above, n)) for c in causes)))
    return cuts[n]


def follows(failed):
    """what follows when these fail"""
    true = set(failed)
    while more := {x for cs, x in gates if x not in true and true.issuperset(cs)}:
        true |= more
    return true


def check_cuts(upto=3):
    found = {h: [] for h in hazards}
    tried = 0
    for size in range(1, upto + 1):
        for s in map(frozenset, itertools.combinations(basic, size)):
            tried += 1
            for h in follows(s) & set(hazards):
                if not any(o <= s for o in found[h]):
                    found[h].append(s)
    for h in hazards:
        if set(found[h]) != {c for c in cut(h) if len(c) <= upto}:
            fail(f"{h}: the cut sets differ")
    return tried


# --- the report

def words(n):
    return n.replace("_", " ")


def short(path):
    return path.replace("pump.func.", "").replace("pump.board.", "board.")


def said(n):
    """an event's doc, without how it stands to EMV2"""
    return re.sub(r"\s*Not in EMV2[^.]*$", "", events[n]["doc"]).rstrip(". ") + "."


def first(doc):
    """a doc's first sentence, for a table"""
    return re.split(r"(?<=[^A-Z.])\.\s", doc + " ")[0].rstrip(". ").replace("|", "/")


def table(head, rows):
    return ["| " + " | ".join(head) + " |", "|" + "---|" * len(head)] + ["| " + " | ".join(r) + " |" for r in rows] + [""]


def tree(n, depth=0, seen=None):
    seen = set() if seen is None else seen
    e = events[n]
    pad = "  " * depth
    if n in basic:
        return [f"{pad}- {words(n)}"]
    if n in seen:
        return [f"{pad}- **{words(n)}** (as above)"]
    seen.add(n)
    out = [f"{pad}- **{words(n)}**" + (f": {first(e['doc'])}" if depth else "")]
    for causes in into[n]:
        if len(causes) == 1:
            out += tree(causes[0], depth + 1, seen)
        else:
            out.append(f"{pad}  - both of:")
            for c in causes:
                out += tree(c, depth + 2, seen)
    return out


def report(alarms, theorems, tried):
    single = {h: [next(iter(c)) for c in cut(h) if len(c) == 1] for h in hazards}
    pairs = {h: [c for c in cut(h) if len(c) == 2] for h in hazards}
    grave = ["overdose", "wrong_drug", "air_infused"]
    blind = "error_detector_blind"
    o = ["# Hazard analyses", "",
         "*Generated by `analyze.py` from `iPCA_Error_Model.sysml`:  change the model, then run "
         "`python3 Hazards/analyze.py`. Don't edit this file.*", "",
         "These are a functional hazard assessment (FHA), a failure modes and effects analysis (FMEA) and "
         "fault trees (FTA) of the pump's design, as modeled.", "",
         "## What this is not", "",
         "- **Not reviewed.** No clinician, risk manager or hardware engineer has looked at it. The list of "
         "failures is the model's, and may be incomplete.",
         "- **Not a probability.** The failure rates in `iPCA_Properties.sysml` were chosen arbitrarily, so "
         "none is used. A failure that suffices alone may be very rare, and a pair may not be.",
         "- **Not about a device.** It says what the design would do, given what its proofs assume. Nothing "
         "has been built or tested.",
         "- **Not everything.** Left out:  a malicious network, electrical shock, contamination, allergy, "
         "electromagnetic interference and mechanical injury.", "",
         "## Summary", "",
         f"The model has {len(basic)} failures, {sum(events[n]['kind'] == 'Human_Error' for n in basic)} of them "
         f"people's errors, and {len(hazards)} hazards. A *cut set* is a set of failures that can bring a hazard "
         "about together, with none to spare.", ""]
    o += table(["Hazard", "Severity", "One failure suffices", "Two needed", "Three or more"],
               [[words(h), events[h]["severity"][0].split("::")[1], str(len(single[h])), str(len(pairs[h])),
                 str(len(cut(h)) - len(single[h]) - len(pairs[h]))] for h in hazards])
    o += ["### Where one failure suffices for overdose, wrong drug or air infused", ""]
    for h in grave:
        for n in single[h]:
            o.append(f"- **{words(n)}** → {words(h)}. {said(n)}")
    both = [c for h in grave for c in cut(h) if len(c) > 1]
    o += ["", "R6.3.0(8) says that a component's failure must not harm the patient beyond stopping function. "
          "Those above that are components' failures, not people's, do not meet it: "
          + ", ".join(sorted({words(n) for h in grave for n in single[h] if events[n]["kind"] == "Failure"})) + ".", "",
          "### What the others have in common", "",
          f"Of the {len(both)} cut sets of two or more failures for overdose, wrong drug and air infused, "
          f"{sum(blind in c for c in both)} include **{words(blind)}**, and "
          f"{sum('downstream_monitor_blind' in c for c in both)} include **downstream monitor blind**. "
          "Each is one device that several protections rest on, and nothing in the model tests either while the pump runs. "
          "The upstream monitor measures the flow too, but `Flow_Rate_Checker` doesn't read it.", "",
          "## Functional hazard assessment", "",
          "Harm and severity are from the AADL model's ISO 14971 properties for overdose, under-infusion and "
          "wrong drug. *Unassigned* is for a clinician and a risk manager to decide.", ""]
    o += table(["Function", "Failure condition", "Hazard", "Harm", "Severity"],
               [[events[h]["function"][0], events[h]["condition"][0], words(h), events[h]["harm"][0],
                 events[h]["severity"][0].split("::")[1]] for h in hazards])
    o += ["## Failure modes and effects analysis", "",
          "*Alone*:  the hazards it can cause by itself. *With another*:  those it can cause only with other failures. "
          "*Found at*:  the port where the design is told of it. *Response*:  what the pump then does. **Slows** and "
          "**Stops** are requests to the mechanical pump. A theorem named says what the software does once told, not "
          "that the sensor tells it.", ""]
    for kind, title in (("Failure", "Components"), ("Human_Error", "People")):
        rows = []
        for n in basic:
            e = events[n]
            if e["kind"] != kind:
                continue
            alone = [words(h) for h in hazards if n in single[h]]
            more = [words(h) for h in hazards if n not in single[h] and any(n in c for c in cut(h))]
            rows.append([f"**{words(n)}**", "`" + short(e["component"][0]) + "`", first(e["doc"]),
                         ", ".join(alone) or "none", ", ".join(more) or "none",
                         ", ".join(f"`{short(p).split('.')[-2]}.{p.split('.')[-1]}`" for p in e["found_at"]) or "**nothing**",
                         e["response"][0].split("::")[1] if e["response"] else "none",
                         ", ".join(f"`{p}`" for p in e["proof"]) or "none"])
        o += [f"### {title}", ""] + table(["Failure", "Component", "What happens", "Alone", "With another",
                                          "Found at", "Response", "Proved"], rows)
    o += ["## Fault trees", "",
          "Under each event are its causes. Any one suffices, but where it says *both of*, both are needed. "
          "Names in bold are followed further.", ""]
    for h in hazards:
        o += [f"### {words(h).capitalize()}", "", said(h), ""] + tree(h) + ["", "Minimal cut sets:", ""]
        o += [f"- One failure ({len(single[h])}): " + ("; ".join(words(n) for n in single[h]) or "none")]
        for size in range(2, max(map(len, cut(h))) + 1):
            these = [c for c in cut(h) if len(c) == size]
            if these:
                o.append(f"- {['Two', 'Three', 'Four', 'Five', 'Six'][size - 2]} failures ({len(these)}): "
                         + "; ".join(" + ".join(words(n) for n in basic if n in c) for c in these))
        o.append("")
    o += ["## What `analyze.py` checked", "",
          "- Every failure leads to a hazard, except " + ", ".join(words(n) for n in sorted(NO_HAZARD))
          + ", whose entries in the model say why not. No event causes itself.",
          f"- For {alarms} failures, what the pump is said to do is what `Alarm_Thread`'s transitions do when told.",
          f"- The {theorems} theorems named are in `Lean/`.",
          f"- The cut sets of up to three failures are the same found another way, by trying all {tried:,} sets of "
          "up to three.", ""]
    return "\n".join(o)


check_shape()
text = report(check_responses(), check_theorems(), check_cuts())
if "--check" in sys.argv:
    if OUT.read_text() != text:
        fail("Hazards/README.md is out of date")
    print("Hazards/README.md is up to date")
else:
    OUT.write_text(text)
    print(f"wrote {OUT.relative_to(ROOT)}: {len(basic)} failures, {len(gates)} causations, "
          + ", ".join(f"{h} {len(cut(h))}" for h in hazards))
