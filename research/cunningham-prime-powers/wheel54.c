/* Find one padded nine-prime tuple. A Fermat test only filters candidates.
   Trial division verifies every reported prime independently. */
#include <stdio.h>
#include <stdint.h>
#include <inttypes.h>
typedef uint64_t U;
static int prime(U n){
  if(n<2 || !(n&1)) return n==2;
  for(U k=3;k<=n/k;k+=2) if(n%k==0) return 0;
  return 1;
}
static int fermat(U n){
  U a=2,b=n-1,c=1;
  while(b){
    if(b&1)c=(__uint128_t)c*a%n;
    a=(__uint128_t)a*a%n;
    b>>=1;
  }
  return c==1;
}
static int ps[256],k=0;
static unsigned char forbidden[256][1024];
static int check(U u,int l,int h){
  for(int i=l;i<h;i++) if(forbidden[i][u%ps[i]]) return 0;
  return 1;
}
static int list[1700000];
int main(void){
  int wheel=1,m=0,j=0;
  for(int p=5;p<1024;p+=2)if(prime(p)){
    ps[k]=p;
    if(p<=19){wheel*=p;j++;}
    for(int u=0;u<p;u++){
      int x=(1542*u+641)%p;
      for(int a=0;a<=8;a++){
        if(x==0)forbidden[k][u]=1;
        x=(2*x+1)%p;
      }
    }
    k++;
  }
  for(int u=0;u<wheel;u++) if(check(u,0,j))list[m++]=u;
  for(U v=0;v<UINT64_C(5000000000000);v+=wheel){
    for(int h=0;h<m;h++){
      U u=v+list[h];
      if(!check(u,j,k))continue;
      U x=1542*u+641,z=x;int good=1;
      for(int i=0;i<=8;i++,z=2*z+1)if(!fermat(z)){good=0;break;}
      if(!good)continue;
      z=x;
      for(int i=0;i<=8;i++,z=2*z+1)if(!prime(z)){good=0;break;}
      if(!good)continue;
      printf("u=%"PRIu64" t=%"PRIu64"\n",u,12*u+4);
      for(int i=0;i<=8;i++,x=2*x+1)printf("%"PRIu64"\n",x);
      return 0;
    }
  }
  return 1;
}
