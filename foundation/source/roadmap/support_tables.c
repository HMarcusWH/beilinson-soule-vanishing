/* Enumerate the degree-four partial multiplication tables.
   Compile with cc -O3 -std=c11 support_tables.c -o support_tables
   Run ./support_tables 6 tables.txt. Recheck all leaves with support_extra.py.
   The companion note explains closure, branching and the small rank test. */
#if defined(BUNDLED_CLANG)
#include <stdint.h>
#include <stddef.h>
extern void *malloc(size_t);
extern void *calloc(size_t,size_t);
extern void free(void *);
extern void exit(int);
typedef void FILE;
extern FILE *fopen(const char*,const char*);
extern int fclose(FILE*);
extern int fprintf(FILE*,const char*,...);
extern int printf(const char*,...);
extern int fflush(FILE*);
extern int ferror(FILE*);
extern int memcmp(const void*,const void*,size_t);
extern void *memcpy(void*,const void*,size_t);
#else
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#endif
#define ENSURE(p) do{ if(!(p)){printf("Failed line %d\n",__LINE__);exit(2);} }while(0)
enum { MAXN=8, M=20*MAXN+1, R=5*MAXN, PRIME=1000003 };
typedef unsigned char u8;
typedef struct { u8 a,b,c; } Triple;
typedef struct { u8 a,b,c,d; } Word;
typedef struct Node { struct Node *next; u8 n; u8 v[]; } Node;
static Node **seen;
typedef struct { u8 n; u8 v[M]; } Slot;
static Slot *recent;
/* For the largest run retain an exact set of reported leaves, and only
   a bounded cache of visited states. Evictions can only cause extra work.
   No hash equality is ever used instead of comparing the full partition. */
enum { CACHE_BITS=22 };
static int bounded;
static size_t mask;
static long long calls,states,matched,needed;
static FILE *out;
static int limit;
static Word words[MAXN];
static Triple faces[MAXN][5], laws[MAXN*60];
static u8 inverse[M];

static u8 e(int i,int a,int b) {
    return a==b?0:20*i+4*a+b-(b>a)+1;
}
static void init(void) {
    int t=0;
    for(int i=0;i<limit;i++) {
        words[i]=(Word){e(i,0,1),e(i,1,2),e(i,2,3),e(i,3,4)};
        for(int j=0;j<5;j++) {
            int p[4],m=0;
            for(int k=0;k<5;k++) if(k!=j) p[m++]=k;
            faces[i][j]=(Triple){e(i,p[0],p[1]),e(i,p[1],p[2]),e(i,p[2],p[3])};
        }
        for(int a=0;a<5;a++) for(int b=0;b<5;b++) if(b!=a) {
            inverse[e(i,a,b)]=e(i,b,a);
            for(int c=0;c<5;c++) if(c!=a&&c!=b)
                laws[t++]=(Triple){e(i,a,b),e(i,b,c),e(i,a,c)};
        }
    }
    ENSURE(t==60*limit);
    int power=1;
    for(int i=0;i<limit;i++) power*=5;
    ENSURE(power<PRIME);
    for(int i=2;i*i<=PRIME;i++) ENSURE(PRIME%i);
    bounded=limit>=8;
#if defined(BOUNDED)
    bounded=1;
#endif
    mask=((size_t)1 << (bounded?17:limit<=5?17:limit==6?22:24))-1;
    if(bounded) {
        recent=calloc((size_t)1 << CACHE_BITS,sizeof(Slot));
        ENSURE(recent);
    }
    seen=calloc(mask+1,sizeof(Node*));
    ENSURE(seen);
}
static int join(u8 *v,int a,int b) {
    a=v[a]; b=v[b];
    if(a==b) return 0;
    while(a!=v[a]) a=v[a];
    while(b!=v[b]) b=v[b];
    if(a==b) return 0;
    if(a>b) v[a]=b; else v[b]=a;
    return 1;
}
static int close_state(u8 *v,int n) {
    int more,len=20*n+1;
    /* Use generation tags, so each pass need not clear a quadratic array. */
    static unsigned int tag[M*M], gen;
    static u8 val[M*M];
    do {
        if(++gen==0) { for(int i=0;i<M*M;i++) tag[i]=0; ++gen; }
        for(int i=1;i<len;i++) v[i]=v[v[i]];
        for(int i=1;i<=20;i++) if(v[i]==0) return 0;
        uint32_t ids[MAXN];
        for(int i=0;i<n;i++) {
            Word w=words[i];
            if(!(v[w.a]&&v[w.b]&&v[w.c]&&v[w.d])) return 0;
            ids[i]=(((uint32_t)v[w.a]<<24)|(v[w.b]<<16)|(v[w.c]<<8)|v[w.d]);
            for(int j=0;j<i;j++) if(ids[i]==ids[j]) return 0;
        }
        more=0;
        for(int i=1;i<len;i++) if(i!=v[i]) more|=join(v,inverse[i],inverse[v[i]]);
        for(int i=0;i<60*n;i++) {
            Triple w=laws[i];
            int x=v[w.a],y=v[w.b],z=v[w.c];
            if(!x) more|=join(v,w.b,w.c);
            else if(!y) more|=join(v,w.a,w.c);
            else if(x==v[inverse[w.b]]) more|=join(v,w.c,0);
            else if(tag[x*M+y]==gen) more|=join(v,val[x*M+y],w.c);
            else { tag[x*M+y]=gen; val[x*M+y]=z; }
        }
    } while(more);
    return 1;
}
static int old(const u8 *v,int n,int leaf) {
    size_t h=n,len=20*n+1;
    for(size_t i=1;i<len;i++) h=(h^v[i])*16777619u;
    h^=h>>23;
    if(bounded&&!leaf) {
        Slot *a=&recent[h&(((size_t)1 << CACHE_BITS)-1)];
        if(a->n==n&&!memcmp(a->v,v,len)) return 1;
        a->n=n; memcpy(a->v,v,len);
        ++states;
        return 0;
    }
    size_t index=h&mask;
    for(Node *a=seen[index];a;a=a->next)
        if(a->n==n&&!memcmp(a->v,v,len)) return 1;
    Node *a=malloc(sizeof(Node)+len);
    ENSURE(a);
    a->next=seen[index]; a->n=n; memcpy(a->v,v,len);
    seen[index]=a; if(!leaf) ++states;
    return 0;
}
static int rank(int D[R][MAXN],int r,int n,int first) {
    /* Each column has l1 norm <= 5. All minors have absolute value < PRIME. */
    long long B[R][MAXN];
    for(int i=0;i<r;i++) for(int j=first;j<n;j++) B[i][j]=D[i][j];
    int p=0;
    for(int j=first;j<n;j++) {
        int i=p;
        while(i<r&&!B[i][j]) i++;
        if(i==r) continue;
        for(int k=j;k<n;k++) {
            long long tmp=B[p][k]; B[p][k]=B[i][k]; B[i][k]=tmp;
        }
        for(i=p+1;i<r;i++) if(B[i][j]) {
            long long m=B[i][j];
            for(int k=j;k<n;k++) B[i][k]=(B[p][j]*B[i][k]-m*B[p][k])%PRIME;
        }
        p++;
    }
    return p;
}
typedef struct { Triple t; int i,j; unsigned owners; int vanish; } Row;
static int same(Triple p,Triple q){ return p.a==q.a&&p.b==q.b&&p.c==q.c; }
static void visit(const u8*,int,Triple,Triple);
static void extend(const u8 *v,int n,Triple x) {
    if(n==limit) return;
    u8 ext[M]; memcpy(ext,v,20*n+1);
    for(int t=20*n+1;t<=20*n+20;t++) ext[t]=t;
    for(int j=0;j<5;j++) visit(ext,n+1,x,faces[n][j]);
}
static void vanish(const u8 *v,int n,Row x) {
    int a=x.j==1?x.t.a:x.j==2?x.t.b:x.t.c;
    visit(v,n,(Triple){a,0,0},(Triple){0,0,0});
}
static void visit(const u8 *in,int n,Triple p,Triple q) {
    ++calls;
    if(bounded&&calls%100000000==0) {
        printf("calls=%lld visits=%lld leaves=%lld\n",calls,states,needed);
        fflush(out); fflush(NULL);
    }
    u8 v[M]; memcpy(v,in,20*n+1);
    join(v,p.a,q.a); join(v,p.b,q.b); join(v,p.c,q.c);
    if(!close_state(v,n)||old(v,n,0)) return;
    Row rows[R];
    int D[R][MAXN]={{0}},r=0;
    for(int i=0;i<n;i++) for(int j=0;j<5;j++) {
        Triple t=faces[i][j];
        Triple x={v[t.a],v[t.b],v[t.c]};
        if(!x.a||!x.b||!x.c) continue;
        int k=0;
        while(k<r&&!same(rows[k].t,x)) k++;
        if(k==r) rows[r++]=(Row){x,i,j,0,1};
        rows[k].owners|=(1u<<i);
        if(!i||j==0||j==4) rows[k].vanish=0;
        D[k][i]+=1-2*(j%2);
    }
    for(int k=0;k<r;k++) {
        Row x=rows[k];
        unsigned u=1u<<x.i;
        if(x.owners!=u) continue;
        ENSURE(D[k][x.i]);
        if(x.i&&x.j>0&&x.j<4) vanish(v,n,x);
        for(int l=0;l<r;l++) if(rows[l].owners & ~u) visit(v,n,x.t,rows[l].t);
        extend(v,n,x.t);
        return;
    }
    ++matched;
    if(rank(D,r,n,0)==rank(D,r,n,1)) {
        if(bounded&&old(v,n,1)) return;
        needed++;
        for(int i=0;i<20*n+1;i++) ENSURE(fprintf(out,"%d%c",(int)v[i],i==20*n?'\n':' ')>0);
        return;
    }
    for(int i=0;i<r;i++) if(rows[i].vanish) vanish(v,n,rows[i]);
    for(int i=0;i<r;i++) for(int j=i+1;j<r;j++) visit(v,n,rows[i].t,rows[j].t);
    for(int i=0;i<r;i++) extend(v,n,rows[i].t);
}
int main(int argc,char **argv) {
    ENSURE(argc==3&&argv[1][0]>='1'&&argv[1][0]<='8'&&!argv[1][1]);
    limit=argv[1][0]-'0';
    init();
    out=fopen(argv[2],"wx"); ENSURE(out);
    u8 v[21]; for(int i=0;i<=20;i++) v[i]=i;
    visit(v,1,(Triple){0,0,0},(Triple){0,0,0});
    ENSURE(!ferror(out)&&!fclose(out));
    printf("limit=%d calls=%lld state_visits=%lld matched=%lld leaves=%lld\n",
           limit,calls,states,matched,needed);
    for(size_t i=0;i<=mask;i++) {
        Node *a=seen[i];
        while(a){ Node *t=a->next; free(a); a=t; }
    }
    free(seen); free(recent);
    return 0;
}
