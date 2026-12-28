"""Generate an assurance case in SysML from the PREMIS export's tree (json2tree.py's output).

It wrote the first version of PCAAssurance.sysml, which has been changed since and is now the source:
it won't write over an existing file.
"""
import json, re, sys, textwrap, collections, urllib.parse

TREE, PCAREQ, OUT = sys.argv[1:4]
top = json.load(open(TREE))
DATE = '2026-12-16'

# --- PCARequirements:  name -> number
reqs = {}
for m in re.finditer(r"^  requirement (?:<'([^']+)'> )?([A-Za-z0-9_]+) : PCA_Requirement", open(PCAREQ).read(), re.M):
    reqs[m.group(2)] = m.group(1)
lreqs = {k.lower(): k for k in reqs}

def req_name(text):
    t = urllib.parse.unquote(text).strip().lower()
    t = re.sub(r'^c(?=ice )', '', t)                      # "cICE KVO rate"
    t = re.sub(r'\bice\b', 'network', t)                   # ICE became the network
    t = t.replace("drug's", 'drugs').replace("patient's", 'patients').replace("clinician's", 'clinicians')
    t = re.sub(r'[^a-z0-9]+', '_', t).strip('_')
    return lreqs.get(t)

OLDNUM = re.compile(r'R?\.?(\d+\.\d+\.\d+\(\d+\))')
def requirement_of(ref):
    """the PCARequirements requirement a requirement reference cites, and its old number"""
    title = ref['title']
    if not re.match(r'(Requirements?:?|Reference to requirements|Clinician Authentication|Labeling)', title):
        return None, None
    loc = ref.get('location') or ''
    m = re.search(r'nameddest=(.*)$', loc)
    name = req_name(m.group(1)) if m else None
    if not name:
        t = re.sub(r'^Requirements?:?\s*', '', title)
        t = re.sub(r'^R?\.?\d+\.\d+\.\d+\(\d+\):?\s*', '', t)
        name = req_name(t)
    if not name and re.search(r'Labeling', title):
        name = 'labeling'
    old = OLDNUM.search(title)
    return name, old.group(1) if old else None

# --- the AADL architecture, now the iPCA SysML model:  each AADL component is the pump's part (a
# feature chain from the case's subject, pump), or the part def where the pump has no such part;  each
# AADL package its iPCA package.  With each, the SysML file that declares it.
OP = 'pump.func.operation_subsystem.operation_process'
CP = 'pump.func.gui_subsystem.control_panel'
COMPONENT = [
    (r'PCA_Alarm::Flow_Rate_Checker', [('pump.func.safety_subsystem.alarm_process.flow_rate', 'iPCA_Safety')]),
    (r'PCA_Boss::Boss_Thread', [(OP + '.operation_threads.boss', 'iPCA_Boss')]),
    (r'pca_speaker.*ui_thread', [(CP + '.audible', 'iPCA_Control_Panel'),
                                 (CP + '.ui_process.ui_thread', 'iPCA_Control_Panel')]),
    (r'PCA_Control_Panel(::|\.)ui_thread', [(CP + '.ui_process.ui_thread', 'iPCA_Control_Panel')]),
    (r'PCA_Control_Panel::pca_speaker', [(CP + '.audible', 'iPCA_Control_Panel')]),
    (r'PCA_Drug_Library::drug_library_thread', [(OP + '.drug_library', 'iPCA_Drug_Library')]),
    (r'PCA_Mechanical::scanner', [('pump.func.operation_subsystem.scanner', 'iPCA_Operation')]),
    (r'PCA_Operation_Threads::ICE_[tT]hread', [('pump.func.communication_subsystem.network_controller.nit',
                                                'iPCA_Communication')]),
    (r'PCA_Operation_Threads::Patient_Bolus_Checker', [(OP + '.operation_threads.patient_bolus_checker',
                                                        'iPCA_Operation_Threads')]),
    (r'PCA_Operation_Threads::Prescription_Checker', [(OP + '.operation_threads.prescription_checker',
                                                       'iPCA_Operation_Threads')]),
    (r'PCA_Power::power_control', [('pump.func.power_subsystem.pwr', 'iPCA_Power')]),
    (r'PCA_Pump::PCA_memory', [('pump.board.cpu.ram', 'iPCA_Hardware'), ('pump.board.cpu.rom', 'iPCA_Hardware')]),
    (r'PCA_Safety::error_detector', [('pump.func.safety_subsystem.error_detect', 'iPCA_Hardware')]),
    (r'PCA_Safety::safety', [('pump.func.safety_subsystem', 'iPCA_Safety')]),
    (r'PCA_Security::[sS]ecurity', [('pump.func.security_subsystem', 'iPCA_Security')]),
    (r'PCA_System::ice_bus_adaptor', [('pump.func.communication_subsystem.network_controller',
                                       'iPCA_Communication')]),
]
PACKAGE = {'PCA_Alarm': 'iPCA_Safety_Subsystem', 'PCA_Assertions': 'iPCA_Assertions', 'PCA_Boss': 'iPCA_Boss',
           'PCA_Control_Panel': 'iPCA_Control_Panel', 'PCA_Display': 'iPCA_HMI',
           'PCA_Drug_Library': 'iPCA_Drug_Library', 'PCA_Fluid': 'iPCA_Peripherals',
           'PCA_Mechanical': 'iPCA_Hardware', 'PCA_Operation': 'iPCA_Operation',
           'PCA_Operation_Threads': 'iPCA_Operation_Threads', 'PCA_Power': 'iPCA_Power',
           'PCA_Pump': 'iPCA_Hardware', 'PCA_Safety': 'iPCA_Safety_Subsystem', 'PCA_Security': 'iPCA_Security',
           'PCA_System': 'iPCA_Medical_Device', 'PCA_Types': 'iPCA_Types', 'ICE': 'iPCA_Context',
           'PCA_Error_Model': None}
FILE = {'iPCA_Safety_Subsystem': 'iPCA_Safety'}         # a package's file, where not its name
def architecture_of(ref):
    """[(element, file)] for a reference to the AADL architecture, [] if it has no counterpart"""
    t = ref['title']; loc = ref.get('location') or ''
    if not loc.endswith('.aadl'):
        return None
    for pat, els in COMPONENT:
        if re.search(pat, t):
            return els
    pkg = PACKAGE.get(loc[:-5])
    return [(pkg, FILE.get(pkg, pkg))] if pkg else []

def artifact(e):
    """the expression for an artifact:  a part of the pump, or a package or def by its metaobject"""
    return e if e.startswith('pump.') else f'{e} meta KerML::Element'

def artifacts(els):
    vals = [artifact(e) for e in els]
    return f'ref :>> artifacts = {"(" + ", ".join(vals) + ")" if len(vals) > 1 else vals[0]};'

def location(files):
    return ', '.join(dict.fromkeys(f + '.sysml' for f in files))

# --- text
SKIP = re.compile(r'(See details in section|Link\(s\) to this node in section|Section \d+\. |'
                  r'Link to description in section|Evidence:|Repository:)')
def clean_body(n):
    """the paragraphs of an element's text:  a gap wider than a line's starts a new one"""
    paras = []; prev = None
    for b, g in zip(n['body'], n.get('geo', [None] * len(n['body']))):
        if SKIP.match(b) or re.fullmatch(r'\d+\.', b):
            prev = None; continue
        b = re.sub(r'^\d+ {2}(?=\S)', '', b)
        new = (prev is None or g is None or g[0] != prev[0] or g[1] - prev[1] > 14)
        if new: paras.append(b)
        else: paras[-1] += ' ' + b
        prev = g
    return paras

def doc(paras, ind):
    if not paras:
        return []
    width = max(50, 100 - len(ind) - 3)
    out = [ind + 'doc', ind + '/*']
    for i, p in enumerate(paras):
        p = p.replace('*/', '* /')
        if i:
            out.append(ind + ' *')
        for w in textwrap.wrap(p, width, break_long_words=False, break_on_hyphens=False):
            out.append(ind + ' * ' + w)
    out.append(ind + ' */')
    return out

def comment(text, ind, note=None):
    width = max(50, 100 - len(ind) - 3)
    w = textwrap.wrap(f'SFS ({DATE}):  ' + text, width, break_long_words=False, break_on_hyphens=False)
    pre = [ind + ' * ' + note, ind + ' *'] if note else []
    return [ind + 'comment', ind + '/*'] + pre + [ind + ' * ' + x for x in w] + [ind + ' */']

def qname(t):
    return "'" + t.replace('\\', '\\\\').replace("'", "\\'") + "'"

ID = re.compile(r'^(Claim|Strategy|Rationale) (\d[0-9A-Z.]*[0-9A-Z])\b|^#(D[0-9A-Za-z.]*[0-9A-Za-z])')
def short(n):
    m = ID.match(n['title'])
    if not m:
        return ''
    if m.group(3):
        return f"<'{m.group(3)}'> "
    return f"<'{m.group(1)[0]}{m.group(2)}'> "

# --- preprocess:  locations, names, links
def prep(n, path):
    n['text'] = n.get('paras', [])
    if n.get('id'):
        ids[n['id']] = n
    seen = collections.Counter()
    for c in n['children']:
        seen[c['title']] += 1
        c['name'] = c['title'] if seen[c['title']] == 1 else f"{c['title']} ({seen[c['title']]})"
    n['path'] = path
    for c in n['children']:
        prep(c, path + [c['name']])

top['name'] = top['title']
ids = {}
prep(top, [])
argument = top['children'][0]            # "An argument that ..." (Cxt1)
def link_target(n):
    t = ids.get(n['target'])
    return t['path'] if t else None

# --- report data
stats = collections.Counter(); unmapped = []; renumbered = []; repos = collections.Counter()

def chain(path):
    # path below the case:  the argument's information first
    if len(path) > 1 and path[1] == GOAL['name']:
        path = path[1:]             # the goal is the case's, not the argument's information's
    return '.'.join(qname(x) for x in path)

KEYWORD = {'Claim': 'requirement', 'Fact': 'requirement', 'Assumption': 'requirement',
           'Rationale': 'requirement', 'Strategy': '#Strategy', 'Information': 'item',
           'Reference': 'item'}

def requirements_cited(claim):
    out = []
    for s in claim['children']:
        if s['type'] != 'Strategy':
            continue
        for f in s['children']:
            if f['type'] != 'Fact':
                continue
            for r in f['children']:
                if r['type'] == 'Reference':
                    name, _ = requirement_of(r)
                    names = [name] if name else (placeholder(r, (claim, s, f)) or ([], [], ''))[0]
                    for nm in names:
                        if nm not in out:
                            out.append(nm)
    return out

def emit(n, owner, ind, out, anc=()):
    t = n['type']; stats[t] += 1
    nm = short(n) + qname(n['name'])
    if t == 'ReferenceLink':
        target = link_target(n)
        out.append(f'{ind}ref item {nm} :> evidence = {chain(target)};' if target else
                   f'{ind}ref item {nm} :> evidence;  // link target not found')
        return
    if t == 'Claim':
        decl = f'{ind}requirement {nm} : Claim :> ' + ('claims' if owner == 'Information' else 'premises')
    elif t in ('Fact', 'Assumption'):
        decl = f'{ind}requirement {nm} : {t} :> premises'
    elif t == 'Rationale':
        decl = f'{ind}requirement {nm} : Rationale :> rationale'
    elif t == 'Strategy':
        decl = f'{ind}#Strategy {nm} :> strategies'
    elif t == 'Information':
        decl = f'{ind}item {nm} : Information :> information'
    elif t == 'Reference':
        decl = f'{ind}item {nm} : Reference :> evidence'
    body = doc(n['text'], ind + '  ')
    inner = []
    if t == 'Reference':
        name, old = requirement_of(n)
        arch = architecture_of(n)
        ph = None if name or arch is not None else placeholder(n, anc)
        loc = (location(f for _, f in arch) if arch else None) if arch is not None else \
              (location(f for _, f in ph[1]) if ph and ph[1] else n['location'])
        if loc:
            inner.append(f'{ind}  :>> location = "{loc}";')
        if name:
            inner.append(f'{ind}  ref :>> artifacts = PCARequirements::{name};')
            new = reqs[name]
            note = f"the requirement is PCARequirements' {name}" + (f', {new}' if new else '')
            if old and new and 'R' + old != new:
                note += f' (R{old} in Draft 0.11)'; renumbered.append((old, new, name))
            inner += comment(note + '.', ind + '  ')
            stats['requirement refs'] += 1
        elif re.match(r'Requirements?: Draft', n['title']):
            inner.append(f'{ind}  ' + artifacts(['PCARequirements']))
            inner += comment('the Requirements are now those of the Open PCA Pump Requirements '
                             '(artifact-requirements), modeled in PCARequirements.', ind + '  ', n.get('note'))
        elif arch is not None:
            if arch:
                els = [e for e, _ in arch]
                inner.append(f'{ind}  ' + artifacts(els))
                inner += comment('the AADL ' + n['location'] + "'s " + re.sub(r'^Architecture: ', '', n['title'])
                                 + ' is now ' + ' and '.join(els) + ' in SysML.', ind + '  ')
                stats['architecture refs'] += 1
            else:
                inner += comment('the AADL ' + n['location'] + ' has no counterpart in the SysML model.', ind + '  ')
        elif re.search(r'BLESS proof', n['title']):
            inner += comment('the BLESS proofs are now the SFS Proof Assistant\'s:  the proof obligations '
                             'in PO, from VCgen, proved in Lean (Lean, checked by lake build).', ind + '  ')
        elif ph:
            rq, ar, note = ph
            if rq:
                vals = ', '.join(f'PCARequirements::{r}' for r in rq)
                inner.append(f'{ind}  ref :>> artifacts = {"(" + vals + ")" if len(rq) > 1 else vals};')
            if ar:
                inner.append(f'{ind}  ' + artifacts([e for e, _ in ar]))
            inner += comment(note, ind + '  ')
            stats['placeholders filled'] += 1
        elif re.match(r'Requirement|Reference to requirements', n['title']):
            unmapped.append(n['title'])
    if t == 'Strategy' and n.get('isCounter'):
        inner.append(f'{ind}  :>> isCounter = true;')
        stats['counter-strategies'] += 1
    if t == 'Claim':
        cited = requirements_cited(n) if n['type'] == 'Claim' else []
        if n is GOAL:
            cited = ['g0_safe_pain_relief']
        for r in cited:
            inner.append(f'{ind}  require PCARequirements::{r};')
        if cited:
            stats['claims requiring'] += 1
    kids = []
    for c in n['children']:
        emit(c, t, ind + '  ', kids, anc + (n,))
    if not (body or inner or kids):
        out.append(decl + ';')
        return
    out.append(decl + ' {')
    out += body
    if body and (inner or kids):
        out.append('')
    out += inner
    if inner and kids:
        out.append('')
    out += kids
    out.append(ind + '}')

PROOF = ('the formal specification is now the @Assert contracts of the SysML model (iPCA), and the proof '
         'the SFS Proof Assistant\'s:  the proof obligations in PO, from VCgen, proved in Lean (Lean).')
PH = {
    ('C2.2.A.1.1', 'Reference to AADL architecture component'):
        ([], [('pump.func.sensors_actuators.downstream', 'iPCA_Peripherals')],
         'detect air-in-line embolism is allocated to the downstream monitor.'),
    ('C2.2.A.2.1', 'Reference to requirements for mitigation'):
        (['detect_upstream_occlusion', 'detect_downstream_occlusion'], [],
         'the requirements are PCARequirements\' detect upstream occlusion and detect downstream occlusion.'),
    ('C2.2.A.2.1', 'Reference to AADL architecture component'):
        ([], [('pump.func.sensors_actuators.upstream', 'iPCA_Peripherals'), ('pump.func.sensors_actuators.downstream', 'iPCA_Peripherals')],
         'detecting occlusion is allocated to the upstream and downstream monitors.'),
    ('C2.2.A.2.2', 'Reference to requirements for mitigation'):
        (['upstream_occlusion_alarm', 'downstream_occlusion_alarm', 'alarm_pump_rate'], [],
         'the requirements are PCARequirements\' occlusion alarms, and alarm pump rate, by which an '
         'alarm stops the pump.'),
    ('C2.2.A.2.2', 'Reference to AADL architecture component'):
        ([], [('pump.func.safety_subsystem.alarm_process.alarm_thr', 'iPCA_Safety'), ('pump.func.sensors_actuators.pump', 'iPCA_Peripherals')],
         'the occlusion alarms are allocated to the alarm thread;  halting pumping to the pump.'),
    ('C2.2.A.3', 'Reference to requirements for mitigation', 'Trace mitigation to requirements'):
        (['basal_over_infusion_alarm', 'bolus_over_infusion_alarm', 'square_bolus_over_infusion_alarm'], [],
         'no requirement now says the pump is incapable of free flow:  the over-infusion alarms are '
         'issued immediately if the pump goes into free flow.'),
    ('C2.2.A.3', 'Reference to requirements for mitigation', 'Trace mitigation to mechanical pump design'):
        ([], [('pump.func.sensors_actuators.pump', 'iPCA_Peripherals'), ('pump.board.pump', 'iPCA_Hardware')],
         'the mechanical pump, in the SysML model.'),
    ('C2.2.A.4', 'Reference to requirements for mitigation', 'Trace mitigation to requirements'):
        (['reverse_flow', 'continuous_reverse_delivery'], [],
         'the requirements are PCARequirements\' reverse flow and continuous reverse delivery.'),
    ('C2.2.A.4', 'Reference to requirements for mitigation', 'Trace mitigation to mechanical pump design'):
        ([], [('pump.func.sensors_actuators.pump', 'iPCA_Peripherals'), ('pump.board.pump', 'iPCA_Hardware')],
         'the mechanical pump, in the SysML model.'),
}
def placeholder(n, anc):
    if n['location']:
        return None
    if n['title'] == 'Links to formal specification and proof':
        return [], [], PROOF
    claims = [short(a).strip()[2:-2] for a in anc if a['type'] == 'Claim' and short(a)]
    fact = anc[-1]['title'] if anc else ''
    for c in reversed(claims):
        r = PH.get((c, n['title'], fact)) or PH.get((c, n['title']))
        if r:
            return r
    return None

GOAL = next(c for c in argument['children'] if c['title'].startswith('Claim 0'))

lines = []
case_doc = [
    "This assurance case was created to be part of exemplary medical device design artifacts, "
    "demonstrating application of best practices by Kansas State University for the US Food and Drug "
    "Administration's Scholar-in-Residence program through the National Science Foundation (#0932289, "
    "#1239543). As such, this assurance case links to the other artifacts, requirements and design.",
    "This work is protected under the Creative Commons Attribution-Share Alike license: "
    "http://creativecommons.org/licenses/by-sa/3.0"]
body = []
body += doc(case_doc, '    ')
body += ['', '    subject pump : iPCA_Medical_Device::\'PCA_Pump_System.i\';',
         '    ref part context : iPCA_Context::\'Open_PCA_Context.i\' :> environment;', '']
# the argument's information, without Claim 0, which is the goal
arg = dict(argument); arg['children'] = [c for c in argument['children'] if c is not GOAL]
emit(arg, 'case', '    ', body)
body.append('')
g = []
emit(GOAL, 'case', '    ', g)
g[0] = re.sub(r'^(\s*)requirement (.*) : Claim :> premises', r'\1objective \2 :>> goal', g[0])
body += g
case = [f'  case <OpenPCAPump> {qname(top["title"])} : AssuranceCase {{'] + body + ['  }']

hdr = f'''//PCAAssurance.sysml
//the Open PCA Pump's assurance case, from its PREMIS export
package PCAAssurance {{
  doc
  /*
   * The Open PCA Pump's assurance case, in the TRUST-IT style, by SFS-library's AssurancePremis,
   * from the assurance case authored in Argevide's PREMIS ("Open PCA Pump Assurance Case (Brian
   * Larson)", folder R&D / KSU, exported as JSON on 2026-12-08), element for element, each owned
   * by its PREMIS parent:  each element's name is its PREMIS title (its label, then its name,
   * where the label is not one PREMIS made), its doc its PREMIS description;  an element whose
   * title begins with an identifier (Claim 2.2.A, Strategy 2.2.A, Rationale 2.2.A, #D2.2.1) has
   * that as its short name (C2.2.A, S2.2.A, R2.2.A, D2.2.1).  A claim supported by evidence alone
   * is a fact;  a claim with no support is one the argument has yet to support;  a counter-strategy
   * has isCounter true.  The case's subject is the pump, 'PCA_Pump_System.i',
   * in its context, 'Open_PCA_Context.i'.  PREMIS puts Claim 0 under the information "An
   * argument that ...":  here it is the case's goal, beside that information.  A PREMIS link (a
   * reference used again) is a ref bound to the reference it links.  Unless a reference says
   * otherwise, its evidence is in the repository NOR-STA SVN PCAPAC.
   *
   * What the SysML adds, each with a comment beginning SFS, for the requirements and
   * architecture since the PREMIS case was written (Requirements Draft 0.11, the AADL model):
   *   - a reference to a requirement has the requirement of PCARequirements as its artifact, now
   *     numbered as the Open PCA Pump Requirements number it (ICE is now the network:  ICE alarms
   *     is network_alarms);
   *   - a claim whose strategy rests on facts citing requirements requires them, so it holds
   *     when the pump meets them;  Claim 0 requires g0_safe_pain_relief, PCARequirements' root;
   *   - a reference to the AADL architecture has its counterpart in the SysML model as its
   *     artifact, and the SysML file that declares it as its location:  for a component, the
   *     pump's part (the ICE thread is the network interface thread, the ICE bus adaptor the
   *     network controller, PCA memory the CPU's RAM and ROM), or its part def, by its
   *     metaobject, where the pump has no such part;  for a package, the iPCA package, by its
   *     metaobject;
   *   - the BLESS proofs are now the SFS Proof Assistant's (PO, Lean);
   *   - where PREMIS has a placeholder (Reference to requirements for mitigation, to AADL
   *     architecture component, Links to formal specification and proof), the reference cites
   *     what the requirements and model now have, if anything:  free flow, for one, is now met
   *     by the over-infusion alarms, not by the pump being incapable of it.
   * The requirements a claim requires are those PREMIS cites for it, not all that bear on it.
   * The PREMIS text, titles included, is as PREMIS has it, so that the two can be kept in step.
   */

  private import AssurancePremis::*;
'''
text = hdr + '\n' + '\n'.join(case) + '\n}\n'
try:
    open(OUT, 'x').write(text)
except FileExistsError:
    sys.exit(f'{OUT} exists;  write to another file, and compare')
print(dict(stats))
print('unmapped requirement references', unmapped)
print('renumbered', len(renumbered), sorted(set(renumbered))[:60])
