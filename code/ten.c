/*
 * Independent verifier for equation (5.1) in Shao-Zhou, aiXiv:2612.04396v1.
 * There is no invocation of verify_profile.cpp. Each strip is a separate
 * problem, with its offsets already applied to the four L entries.
 *
 * On the ten atoms write R=(p,(1-p)pi) and take an arbitrary positive
 * reference (a,(1-a)sigma). The four events in F have probabilities
 * p+(1-p)pi_j for j=1..4. Let ell_i be their average log loss on atom i
 * using the reference. For each event, log-sum bounds its divergence by
 * KL(p||a)+(1-p)KL(pi_j||sigma_j), with binary KL here.
 * By the singleton inequality in Sec. 5, the four singleton divergences
 * sum to at most twice the full KL(pi||sigma). Thus a minorant for
 * F - B H - c.R is
 *
 * p A + (1-p)[ pi.D + (B-1/2) KL(pi||sigma) ] + (1-B) h(p)
 *
 * A = ell_0 + log(a) - c_0
 * D_i = ell_i + log(1-a) + B log(sigma_i) - c_i.
 *
 * For ANY vector d <= D componentwise, set r = max d - min d.
 * The bracket is at least min d and also at least sigma.d - r^2/2.
 * Indeed with total variation v, pi.d >= sigma.d-rv and KL >= 2v^2
 * (group by sign and use binary curvature >= 4). Complete the square
 * and use B-1/2=0.265 >= 1/4. We test this second bound as well.
 * For a fixed reference the resulting bound is concave in p. Checking
 * two endpoints therefore covers their entire closed interval.
 *
 * The integer log table below uses directed MPFR operations. All subsequent
 * acceptance arithmetic is integral. Floating point only chooses a reference.
 */
#include <inttypes.h>
#include <limits.h>
#include <math.h>
#include <mpfr.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef int64_t I;
typedef uint64_t U;
typedef __int128 W;
#define UNIT INT64_C(10000000000000000)
#define GRID (INT64_C(1)<<36)
#define ENSURE(p) do { if(!(p)){fprintf(stderr,"check failed at line %d: %s\n",__LINE__,#p);abort();} } while(0)
enum { K=65536 };
static I base[K+1];
static I narrow(W x){
    ENSURE(x>=INT64_MIN && x<=INT64_MAX);
    return (I)x;
}
static inline I down(W x,I d){
    ENSURE(d>0);
    return narrow(x/d-(x%d<0));
}
static inline I up(W x,I d){return -down(-x,d);}

static void log_init(void){
    mpfr_t z,l,h;
    mpfr_inits2(128,z,l,h,(mpfr_ptr)0);
    ENSURE(sizeof(long)>=8);
    for(int j=K;j<=2*K;j++){
        ENSURE(mpfr_set_ui(z,j,MPFR_RNDN)==0);
        ENSURE(mpfr_div_2ui(z,z,16,MPFR_RNDN)==0);
        mpfr_log(l,z,MPFR_RNDD); mpfr_log(h,z,MPFR_RNDU);
        mpfr_mul_si(l,l,UNIT,MPFR_RNDD); mpfr_mul_si(h,h,UNIT,MPFR_RNDU);
        I a=mpfr_get_si(l,MPFR_RNDD),b=mpfr_get_si(h,MPFR_RNDU);
        ENSURE(0<=a && a<=b && b-a<=2 && b<UNIT);
        base[j-K]=a;
    }
    mpfr_clears(z,l,h,(mpfr_ptr)0);
}
/* x=2^e (j/K) (1+z) with z < 1/K. u=floor(UNIT*z).
 * z-z^2/2 <= log(1+z) <= z-z^2/2+z^3/3.
 * Total error in UNITs <= 2*(63+1)+1+1+UNIT/(3*K^3) < 160.
 * Truncating the numerator before the positive integer division by j
 * leaves the same floor. */
static inline I log_lo(U x){
    ENSURE(x);
    int sh=__builtin_clzll(x);
    U m=x<<sh;
    U j=m>>47, rem=m&((UINT64_C(1)<<47)-1);
    I u=(U)(((W)rem*UNIT)>>47)/j;
    return (63-sh)*base[K]+base[j-K]+u-up((W)u*u,2*UNIT);
}
static inline I log_hi(U x){return log_lo(x)+160;}

/* For p=k/GRID return a lower bound for GRID*UNIT*h(p). */
static inline W entropy(I k){
    if(k==0||k==GRID)return 0;
    W h=(W)GRID*log_lo(GRID)-(W)k*log_hi(k)-(W)(GRID-k)*log_hi(GRID-k);
    return h>0?h:0;
}
static inline int endpoint(I k,I A,I C){
    W chord=(W)k*A+(W)(GRID-k)*C;
    return chord>=0 || 200*chord+47*entropy(k)>=0;
}

typedef struct {I L[4],f[4],w[4];} Template;
typedef struct {I cost[10];double mass[10];} Instance;
typedef struct {U leaves,variance,attempts;int depth;} Stats;

/* L has scale 10^11, f and w have scale 10^7. UNIT is divisible by
 * 2*10^11 and 10^14. The last term uses log(1+w_i w_j) from above. */
static inline I charge(const Template *x,int i,const Template *y,int j){
    I t=x->w[i]*y->w[j];
    I cap=INT64_C(100000000000000);
    ENSURE(t > -cap);
    I tag=t?up(153*(W)(log_hi(cap+t)-log_lo(cap)),200):0;
    return narrow((W)50000*(x->L[i]+y->L[j])+(W)100*x->f[i]*y->f[j]+tag);
}

static inline int certify_reference(const Instance *p,const I v[10],I lo,I hi,Stats *stats){
    stats->attempts++;
    I rest=0;
    for(int k=1;k<=9;k++)rest+=v[k];
    I y[5],n[5],hits=0,miss=0;
    for(int k=1;k<=4;k++){
        y[k]=log_hi(v[0]+v[k]);n[k]=log_hi(rest-v[k]);
        hits+=y[k];miss+=n[k];
    }
    I A=log_lo(v[0])-up(hits,4)-p->cost[0];
    if(hi==GRID && A<0)return 0;
    I logr=log_lo(rest),small=INT64_MAX,big=INT64_MIN;
    W avg=0;
    for(int k=1;k<=9;k++){
        I loss=miss+(k<=4?y[k]-n[k]:0);
        /* Total count cancels from the event probabilities and log mass.
         * Use one floor on the weighted sum of log counts. */
        I d=down(153*(W)log_lo(v[k])+47*(W)logr-50*(W)loss,200)-p->cost[k];
        if(d<small)small=d;
        if(d>big)big=d;
        avg+=(W)d*v[k];
    }
    /* Every count is in [1,2^56+1] and charges are bounded by 70 UNITs
     * from the input checks. Consequently |d| < 200 UNITs, and the sum
     * of the counts is below 2^60. All products fit signed 128 bits. */
    I gap=big-small, C=small;
    if(gap<2*UNIT){
        I second=down(avg,rest)-up((W)gap*gap,2*UNIT);
        if(second>C)C=second;
    }
    if(!endpoint(lo,A,C)||!endpoint(hi,A,C))return 0;
    if(!endpoint(lo,A,small)||!endpoint(hi,A,small))stats->variance++;
    stats->leaves++;
    return 1;
}

/* Seek a reference by tilting only the four singleton event weights.
 * No assumed accuracy or convergence is needed from this iteration. */
static int cover(const Instance *p,I lo,I hi,int depth,Stats *stats){
    if(depth>stats->depth)stats->depth=depth;
    I v[10];
    /* Use the exact midpoint, including the final unit-width interval. */
    v[0]=(lo+hi)*(INT64_C(1)<<19);
    double q=ldexp((double)(lo+hi),-37);
    double a[10],total=0;
    for(int k=1;k<=9;k++){a[k]=p->mass[k];total+=a[k];}
    for(int it=1;it<=60;it++){
        double r=0;
        for(int k=1;k<=4;k++){
            double miss=(1.-q)*((total-a[k])/total);
            if(!(miss>0 && miss<=1))goto split;
            double odds=(q+(1.-q)*a[k]/total)/miss;
            a[k]=p->mass[k]*pow(odds,50.0/153.0);
            r+=a[k];
        }
        for(int k=5;k<=9;k++)r+=a[k];
        total=r;
        if(it!=3 && it!=7 && it!=14 && it!=27 && it!=60)continue;
        for(int k=1;k<=9;k++){
            double x=ldexp((1.-q)*(a[k]/total),56);
            if(!(x>=0.0 && x<=0x1p56))goto split;
            v[k]=1+(I)x;
        }
        if(certify_reference(p,v,lo,hi,stats))return 1;
        if((depth<5 && it>=3)||(depth<12 && it>=7)||(depth<23 && it>=14))break;
    }
split:
    if(hi<=lo+1){
        fprintf(stderr,"inconclusive at [%" PRId64 ",%" PRId64 "]/2^36\n",lo,hi);
        return 0;
    }
    I mid=(lo+hi)/2;
    return cover(p,lo,mid,depth+1,stats)&&cover(p,mid,hi,depth+1,stats);
}
static int check_pair(const Template *x,const Template *y,Stats *stats){
    Instance ins;
    ins.cost[0]=charge(x,0,y,0);
    int a=1,b=5;
    for(int i=1;i<=3;i++)for(int j=1;j<=3;j++){
        int id=(i<3&&j<3)?a++:b++;
        ins.cost[id]=charge(x,i,y,j);
        ins.mass[id]=exp((double)ins.cost[id]/(0.765*UNIT));
    }
    ENSURE(a==5 && b==10);
    return cover(&ins,0,GRID,0,stats);
}

static I get_number(I bound){
    I x;
    ENSURE(scanf("%" SCNd64,&x)==1 && x>=-bound && x<=bound);
    return x;
}
int main(int argc,char **argv){
    ENSURE(argc==3);
    int part=atoi(argv[1]),parts=atoi(argv[2]);
    ENSURE(0<=part&&part<parts&&parts<=100000);
    log_init();
    printf("checker=ten.c part=%d parts=%d threads=%d mpfr=%s\n",part,parts,omp_get_max_threads(),mpfr_get_version());
    I all=0;
    int strips=get_number(303);
    ENSURE(strips==303);
    for(int s=0;s<strips;s++){
        char name[96];
        ENSURE(scanf("%95s",name)==1);
        int N=get_number(6400);
        ENSURE(N>0);
        Template *t=calloc(N,sizeof *t);
        ENSURE(t);
        for(int i=0;i<N;i++){
            for(int j=0;j<4;j++)t[i].L[j]=get_number(INT64_C(3000000000000));
            for(int j=0;j<4;j++)t[i].f[j]=get_number(20000000);
            for(int j=0;j<4;j++)t[i].w[j]=get_number(20000000);
        }
        U done=0,leaves=0,tries=0,refined=0;
        int deepest=0;
        #pragma omp parallel for schedule(dynamic,1) reduction(+:done,leaves,tries,refined) reduction(max:deepest)
        for(int i=part;i<N;i+=parts){
            Stats counts={0};
            for(int j=0;j<=i;j++){
                if(!check_pair(t+i,t+j,&counts)){
                    fprintf(stderr,"inconclusive %s i=%d j=%d\n",name,i,j);
                    abort();
                }
                done++;
            }
            leaves+=counts.leaves; tries+=counts.attempts;refined+=counts.variance;
            if(deepest<counts.depth)deepest=counts.depth;
        }
        U n=(N-1>=part)?1+(N-1-part)/parts:0;
        ENSURE(done==n*(part+1)+n*(n-1)*parts/2 && done<=leaves && leaves<=tries);
        printf("STRIP %s %d %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %d\n",
               name,N,done,leaves,tries,refined,deepest);
        fflush(stdout);
        all+=done;
        free(t);
    }
    char extra[2];
    ENSURE(scanf("%1s",extra)==EOF && !ferror(stdin));
    printf("PASS part %d/%d pairs %" PRId64 "\n",part,parts,all);
    return 0;
}
