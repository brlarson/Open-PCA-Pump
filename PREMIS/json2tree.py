"""PREMIS JSON export -> tree.json (the shape gen.py reads), each element under its PREMIS parent."""
import json, re, sys, html, collections

SRC, OUT = sys.argv[1:3]
J = json.load(open(SRC))

TYPE = {'Claim': 'Claim', 'Evidence': 'Reference', 'Context': 'Information',
        'Justification': 'Rationale', 'Strategy': 'Strategy', 'Assumption': 'Assumption', None: 'ReferenceLink'}
AUTO = re.compile(r'^(Cxt|Ev|G|S|J|A)\d+$')        # PREMIS's own labels, not shown in titles

def norm(s):
    return re.sub(r'\s+', ' ', (s or '').replace(' ', ' ')).strip()

def title(e):
    return norm(e['name']) if AUTO.match(e['label']) else norm(e['label'] + ': ' + e['name'])

def paras(desc):
    """an element's description (HTML) as paragraphs, its spacing kept"""
    t = re.sub(r'[\t\r\n]+', ' ', desc or '')
    t = re.sub(r'<ul[^>]*>.*?</ul>', lambda m: re.sub(r'<li[^>]*>', '\n\u00b7', m.group()), t, flags=re.S)
    t = re.sub(r'<br\s*/?>|</?(p|div|li|ol|ul)\b[^>]*>', '\n', t)
    t = html.unescape(re.sub(r'<[^>]+>', '', t)).replace('\u00a0', ' ')
    return [p for p in (x.strip() for x in t.split('\n')) if p]

# SysML-side edits (kept across regeneration): PREMIS title -> changes
EDITS = {
    'Requirements: Draft 0.11': {
        'title': 'Requirements: Draft 1.0.0', 'location': 'OpenPCArequirements.pdf',
        'note': 'The most recent version of the requirements from KSU corresponding to the AADL version '
                'of the architecture'},
    'TRUST-IT assurance case notation': {
        'location': 'assurance-case-guide-part-1-argument-structure.pdff',
        'paras': ['Basics of TRUST-IT notation are explained in a document on the Argevide.com website. '
                  'https://www.argevide.com/documents/assurance-case-guide-part-1-argument-structure.pdf']},
}

byid = {e['label']: e for e in J if e.get('type')}
kids = collections.defaultdict(list)
for e in J:
    kids[e.get('parent')].append(e)

def node(e):
    t = TYPE[e.get('type')]
    if t == 'ReferenceLink':
        tgt = byid[e['label']]
        tt = EDITS.get(title(tgt), {}).get('title', title(tgt))
        lt = tt if AUTO.match(tgt['label']) else '(' + tgt['label'] + ') ' + tt[len(tgt['label']) + 2:]
        return {'k': 'el', 'type': t, 'title': lt, 'target': e['label'], 'children': []}
    ch = [node(c) for c in kids[e['label']]]
    # a fact is a claim supported by evidence, or a link to it, and by nothing else;  a claim with no
    # support is still a claim, one the argument has yet to support
    kinds = {c['type'] for c in ch} - {'Information'}
    if t == 'Claim' and kinds and kinds <= {'Reference', 'ReferenceLink'}:
        t = 'Fact'
    n = {'k': 'el', 'type': t, 'id': e['label'], 'title': title(e), 'paras': paras(e.get('description')),
         'location': e.get('address'), 'children': ch}
    if e.get('isCounter'):
        n['isCounter'] = True
    n.update(EDITS.get(n['title'], {}))
    return n

roots = [node(e) for e in kids[None]]
top = {'k': 'el', 'type': 'Information', 'title': 'Open PCA Pump Assurance Case', 'id': None,
       'paras': [], 'location': None, 'children': roots}
json.dump(top, open(OUT, 'w'), indent=1)
print(collections.Counter(e.get('type') for e in J), len(roots), 'root(s)')

# what the argument still lacks (the Guide's rules, which AssurancePremis doesn't require)
def lacking(n):
    kinds = {c['type'] for c in n['children']}
    if n['type'] == 'Claim' and not kinds - {'Information'}:
        yield 'claim without support:  ' + n['title']
    if n['type'] == 'Strategy' and not kinds & {'Claim', 'Fact', 'Assumption'}:
        yield 'strategy without a premise:  ' + n['title']
    if n['type'] == 'Strategy' and sum(c['type'] == 'Rationale' for c in n['children']) != 1:
        yield 'strategy without exactly one rationale:  ' + n['title']
    for c in n['children']:
        yield from lacking(c)
for x in lacking(top):
    print(x)
