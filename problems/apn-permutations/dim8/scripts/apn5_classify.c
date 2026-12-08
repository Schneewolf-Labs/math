/* Exact affine canonical augmentation for APN permutations, n <= 5.
 * Normalized output coordinates are introduced greedily. At complete input
 * subspaces, reject tables admitting a smaller affine-coordinate description.
 * Every affine frame is considered; this is not an invariant comparison. */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
static int n=5,N,F[32],prefix[32],np,frontier;
static int source[32];
static uint32_t used,ddt[32];
static uint64_t nodes,solutions,canon_calls,frames;
static double start,limit=1100;
static int stopped;
static double now(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+t.tv_nsec*1e-9;}
/* A partial coordinate frame carries a linear map from output differences to
 * canonical labels. Zero entries in basis[] mean that pivot is unassigned. */
typedef struct {int domain[32],basis[5],image[5],rank,cmp;} Frame;
static int normalize(Frame *s,int v){
  int y=0;
  for(int b=n-1;b>=0;b--) if(v>>b&1){
    if(s->basis[b]){v^=s->basis[b];y^=s->image[b];}
    else {s->basis[b]=v;s->image[b]=y^(1<<s->rank);return 1<<s->rank++;}
  }
  return y;
}
static int frame_rec(Frame s,int size,int end,int origin){
  if(size>=end||size>=32){frames++;return 0;}
  uint32_t span=0;
  for(int i=0;i<size;i++)span|=1u<<(s.domain[i]^origin);
  for(int a=1;a<end;a++)if(!(span>>a&1)){
    Frame t=s;int bad=0;
    for(int i=0;i<size;i++){
      int j=size+i;t.domain[j]=s.domain[i]^a;
      int z=normalize(&t,F[t.domain[j]]^F[origin]);
      if(z<F[j])return 1;
      if(z>F[j]){bad=1;break;}
    }
    if(!bad&&frame_rec(t,2*size,end,origin))return 1;
  }
  return 0;
}
static int canonical(int end){
  canon_calls++;
  for(int t=0;t<end;t++){
    Frame s={0};s.domain[0]=t;
    if(frame_rec(s,1,end,t))return 0;
  }
  return 1;
}
static void dfs(int k,int rank){
  if(stopped)return;
  nodes++;
  if((nodes&1048575)==0&&now()-start>limit){stopped=1;return;}
  if(k>=8&&(k&(k-1))==0&&!canonical(k))return;
  if(k==N||k==frontier){
    solutions++;printf("{\"type\":\"representative\",\"table\":[");
    for(int i=0;i<k;i++)printf("%s%d",i?",":"",F[i]);
    puts("]}");fflush(stdout);return;
  }
  int top=(1<<rank)+(rank<n);
  for(int y=1;y<top;y++){
    if(k<np&&prefix[k]!=y)continue;
    if(used>>y&1)continue;
    int block=1<<(31-__builtin_clz((unsigned)k));
    if(k!=block&&y<F[block])continue;
    if(k==N/2&&y!=__builtin_ctz(~used))continue;
    int j;
    for(j=0;j<k;j++)if(ddt[k^j]>>(y^F[j])&1)break;
    if(j<k)continue;
    for(j=0;j<k;j++)ddt[k^j]|=1u<<(y^F[j]);
    F[k]=y;used|=1u<<y;
    dfs(k+1,rank+(y==(1<<rank)));
    used^=1u<<y;
    for(j=0;j<k;j++)ddt[k^j]^=1u<<(y^F[j]);
    if(stopped)return;
  }
}
static int equal_rec(Frame s,int size,int origin){
  if(size>=N||size>=32)return 1;
  uint32_t span=0;
  for(int i=0;i<size;i++)span|=1u<<(s.domain[i]^origin);
  for(int a=1;a<N;a++)if(!(span>>a&1)){
    Frame t=s;int bad=0;
    for(int i=0;i<size;i++){
      int j=size+i;t.domain[j]=s.domain[i]^a;
      if(normalize(&t,source[t.domain[j]]^source[origin])!=F[j]){bad=1;break;}
    }
    if(!bad&&equal_rec(t,2*size,origin))return 1;
  }
  return 0;
}
static int read_table(char *arg,int *out){
  int k=0;char *p=strtok(arg,",");
  while(p){if(k==32)return 0;out[k++]=atoi(p);p=strtok(NULL,",");}
  return k==N;
}
int main(int argc,char **argv){
  if(argc>1)n=atoi(argv[1]);
  if(n<3||n>5)return 2;
  N=1<<n;
  if(argc>4&&!strcmp(argv[2],"equiv")){
    if(!read_table(argv[3],F)||!read_table(argv[4],source))return 2;
    for(int t=0;t<N;t++){
      Frame s={0};s.domain[0]=t;
      if(equal_rec(s,1,t)){puts("true");return 0;}
    }
    puts("false");return 0;
  }
  if(argc>4)frontier=atoi(argv[4]);
  if(argc>2)limit=atof(argv[2]);
  if(argc>3){char *p=strtok(argv[3],",");while(p){if(np==N)return 2;prefix[np++]=atoi(p);p=strtok(NULL,",");}if(prefix[0])return 2;}
  start=now();used=1;dfs(1,0);
  printf("{\"type\":\"summary\",\"n\":%d,\"complete\":%s,\"nodes\":%"PRIu64",\"representatives\":%"PRIu64",\"canonical_calls\":%"PRIu64",\"frames\":%"PRIu64",\"seconds\":%.6f}\n",n,stopped?"false":"true",nodes,solutions,canon_calls,frames,now()-start);
}
