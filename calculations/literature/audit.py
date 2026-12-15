"""Check the saved monthly title lists and the pinned arXiv RSS snapshots.
Python 3.9+, standard library only. See README.md. No PDF is downloaded.
"""
import argparse
import csv
import datetime as dt
from collections import Counter, defaultdict
from email.utils import parsedate_to_datetime
import hashlib
import pathlib
import re
import time
import urllib.request
import xml.etree.ElementTree as ET

HERE = pathlib.Path(__file__).resolve().parent
REV = 'b91d438c515f0449529375d61d4dbf97dd44387f'
CATS = ('math.PR', 'cond-mat.stat-mech', 'math-ph')
MONTHS = ('2026-11','2026-12')
COUNTS = ((982,386),(623,265),(1089,436))
DATES = [dt.date(2026,11,15)+dt.timedelta(days=i) for i in range(31)]
MISSING = {'2026-11-17','2026-11-18','2026-11-19','2026-11-20','2026-12-15'}
# Apply separately to title and abstract to avoid joining unrelated lines.
RULES = {
    'annihil':r'annihilat',
    'classic':r'Bramson.{0,18}Lebowitz|Johnson.{0,12}Junge.{0,12}Lyu.{0,12}Sivakoff',
    'parking':r'\bparking\b|particle[\s–-]+hole model',
    'rates':r'(?:different|unequal|asymmetric|distinct)\s+(?:(?:positive|particle|initial|random walk)\s+)?(?:diffus\w*|jump rates?|hopping rates?)',
    'two':r'two[\s–-]+(?:type|species|particle|component)\b',
    'reaction':r'diffusion[\s–-]+limited|reaction[\s–-]+diffusion|diffusion[\s–-]+reaction|density decay',
    'A+B':r'(?<![\w])A\s*\+\s*B\s*(?:\\(?:to|rightarrow|longrightarrow)|→|⟶|->|reaction)',
    'collision':r'mutual destruct|(?:opposite|unlike) (?:species|types|colors|colours|particles)|segregat\w*.{0,50}particles',
}
RX = [(name,re.compile(pattern,re.I)) for name,pattern in RULES.items()]
def screen(text):
    return ','.join(name for name,rx in RX if rx.search(text))

def tab(filename,headers,rows):
    with filename.open('w',encoding='utf-8',newline='') as f:
        wr=csv.writer(f,delimiter='\t',lineterminator='\n')
        wr.writerow(headers.split())
        wr.writerows(rows)

def cat_scan(out):
    # Each file is read once by ordinal. Confirm that every advertised slot is present.
    with (HERE/'catalog_titles.tsv').open(encoding='utf-8',newline='') as f:
        entries=list(csv.DictReader(f,delimiter='\t',quoting=csv.QUOTE_NONE))
    sources=[]
    for j,c in enumerate(CATS):
        for k,m in enumerate(MONTHS):
            rows=[z for z in entries if z['category']==c and z['month']==m]
            ids={z['arxiv_id'] for z in rows}
            assert len(ids)==len(rows)==COUNTS[j][k]
            assert [int(z['ordinal']) for z in rows]==list(range(1,len(rows)+1))
            assert all(z['title'].strip() and re.fullmatch(m[2:].replace('-','')+r'\.\d{5}',z['arxiv_id']) for z in rows)
            sources.append((c,m,len(rows),sum(bool(screen(z['title'])) for z in rows),f'https://arxiv.org/list/{c}/{m}?show=2000&skip=0'))
    assert len(entries)==sum(z[2] for z in sources)
    tab(out/'catalog_sources.tsv','category month entries matched_entries url',sources)
    hits=defaultdict(list)
    for z in entries:
        tag=screen(z['title'])
        if tag: hits[z['arxiv_id']].append((tag,z))
    tab(out/'catalog_hits.tsv','arxiv_id categories title_rules title url',
        ((key,','.join(z['category'] for tag,z in value),','.join(sorted({s for tag,z in value for s in tag.split(',')})),
          value[0][1]['title'],'https://arxiv.org/abs/'+key) for key,value in sorted(hits.items())))
    print('catalog',len(entries),'rows',len({z['arxiv_id'] for z in entries}),'IDs',len(hits),'matched IDs')

def rss_scan(out,cache,download):
    cache.mkdir(parents=True,exist_ok=True)
    raw='https://raw.githubusercontent.com/ehijano/rss_fetch/'+REV+'/rss_data/'
    snap=[]; items=[]; totals=Counter()
    hashes={}
    if (HERE/'rss_sources.tsv').exists():
        with (HERE/'rss_sources.tsv').open(encoding='utf-8',newline='') as f:
            hashes={z['url']:z['sha256'] for z in csv.DictReader(f,delimiter='\t') if z['sha256']}
    for day in DATES:
        if day.weekday()>=5: continue
        d=day.isoformat()
        for c in CATS:
            name=f'{d}_{c}.xml'
            url=f'{raw}{c}/{name}'
            file=cache/name
            if d in MISSING:
                snap.append([d,c,'unavailable','','','',url]);continue
            if not file.exists() and download:
                req=urllib.request.Request(url,headers={'User-Agent':'ArxivMetadataAudit/1.0'})
                with urllib.request.urlopen(req,timeout=60) as response:
                    file.write_bytes(response.read())
                time.sleep(0.15)
            data=file.read_bytes()
            sha=hashlib.sha256(data).hexdigest()
            if hashes: assert hashes[url]==sha, 'Changed input: '+url
            blob=hashlib.sha1(b'blob '+str(len(data)).encode('ascii')+b'\0'+data).hexdigest()
            ch=ET.fromstring(data).find('channel')
            assert parsedate_to_datetime(ch.findtext('pubDate')).date()==day
            assert ch.findtext('title').startswith(c+' ')
            n=0
            for n,it in enumerate(ch.findall('item'),1):
                title=it.findtext('title').strip()
                urlid=it.findtext('link').split('/abs/',1)[1]
                desc=it.findtext('description')
                ident,version=re.match(r'arXiv:(\S+)v(\d+)\b',desc).groups()
                assert urlid==ident and title
                abstract=desc.partition('Abstract:')[2].strip()
                assert abstract
                kind=it.findtext('{http://arxiv.org/schemas/atom}announce_type')
                totals[kind]+=1
                items.append([d,c,n,ident,int(version),kind,screen(title),screen(abstract),title])
            snap.append([d,c,'present' if n else 'empty',n,sha,blob,url])
    tab(out/'rss_sources.tsv','date category status entries sha256 git_blob_sha1 url',snap)
    tab(out/'rss_records.tsv','date category ordinal arxiv_id version announce_type title_rules abstract_rules',
        (z[:8] for z in items))
    ids=defaultdict(list)
    for z in items: ids[z[3]].append(z)
    # Union of matches across all dates, versions and categories before deduplication.
    hits=[]
    for key,group in sorted(ids.items()):
        found=[z for z in group if z[6] or z[7]]
        if not found: continue
        labels=lambda ix: ','.join(sorted({tag for z in found for tag in z[ix].split(',') if tag}))
        newest=max(found,key=lambda z:(z[4],z[0]))
        hits.append([key,','.join(sorted({str(z[4]) for z in found})),','.join(sorted({z[1] for z in found})),
                     labels(6),labels(7),newest[-1],'https://arxiv.org/abs/'+key])
    tab(out/'rss_hits.tsv','arxiv_id matched_versions categories title_rules abstract_rules title url',hits)
    print('RSS',len(items),'rows',len(ids),'IDs',len({(z[3],z[4]) for z in items}),'versions',len(hits),'matched IDs',dict(totals))
    assert len(items)==3520 and len(ids)==3033

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--out',type=pathlib.Path,default=pathlib.Path('recheck'))
    ap.add_argument('--xml-dir',type=pathlib.Path,help='Directory of YYYY-MM-DD_CATEGORY.xml')
    ap.add_argument('--download',action='store_true',help='Download missing files of the 51 pinned snapshots to --xml-dir')
    args=ap.parse_args()
    if not __debug__: ap.error('Run without -O or PYTHONOPTIMIZE')
    if args.download and not args.xml_dir: ap.error('--download requires --xml-dir')
    args.out.mkdir(exist_ok=True,parents=True)
    cat_scan(args.out)
    if args.xml_dir: rss_scan(args.out,args.xml_dir,args.download)
    else:
        with (HERE/'rss_records.tsv').open(encoding='utf-8',newline='') as f:
            rows=list(csv.DictReader(f,delimiter='\t'))
        with (HERE/'rss_sources.tsv').open(encoding='utf-8',newline='') as f:
            sources=list(csv.DictReader(f,delimiter='\t'))
        with (HERE/'rss_hits.tsv').open(encoding='utf-8',newline='') as f:
            hits=list(csv.DictReader(f,delimiter='\t'))
        expected = [(z['date'], z['category'], str(n)) for z in sources
                    for n in range(1, int(z['entries'] or 0)+1)]
        assert [(z['date'], z['category'], z['ordinal']) for z in rows] == expected
        ids = {z['arxiv_id'] for z in rows}
        versions = {(z['arxiv_id'], z['version']) for z in rows}
        matched = {z['arxiv_id'] for z in rows if z['title_rules'] or z['abstract_rules']}
        assert sorted(matched) == [z['arxiv_id'] for z in hits]
        assert (len(rows), len(ids), len(versions), len(matched)) == (3520, 3033, 3232, 71)
        print('RSS index only',len(rows),'rows',len(ids),'IDs',
              len(versions),'versions',len(matched),'matched IDs')
if __name__=='__main__': main()
