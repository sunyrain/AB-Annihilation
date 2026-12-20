// Four-dimensional finite mixed projection, using the same FLINT ABI as
// calculations/finite/sum.cpp. See Section 15 for the changes of variable.
#include <algorithm>
#include <cstdlib>
#include <thread>
#include <cstdio>
#include <vector>
#ifdef SYSTEM_FLINT
#include <flint/arb.h>
#include <flint/arb_hypgeom.h>
using ptr=arb_ptr;
#else
using ptr=void*;
#if defined(_WIN64)
using sl=long long;
using ul=unsigned long long;
#else
using sl=long;
using ul=unsigned long;
#endif
static_assert(sizeof(sl)==8, "FLINT wheel declarations require 64-bit limbs.");
extern "C" {
ptr _arb_vec_init(sl); void _arb_vec_clear(ptr,sl);
void arb_set(ptr,ptr);void arb_set_si(ptr,sl);
void arb_add(ptr,ptr,ptr,sl);void arb_sub(ptr,ptr,ptr,sl);
void arb_mul(ptr,ptr,ptr,sl);void arb_addmul(ptr,ptr,ptr,sl);
void arb_mul_ui(ptr,ptr,ul,sl);void arb_div_ui(ptr,ptr,ul,sl);
void arb_inv(ptr,ptr,sl);void arb_sqrt(ptr,ptr,sl);
void arb_printn(ptr,sl,ul);
void arb_hypgeom_legendre_p_ui_root(ptr,ptr,ul,ul,sl);
}
#endif
constexpr int M=255,N=224,H=28,prec=128;
struct A {
 ptr p;
 A():p(_arb_vec_init(1)){}
 A(const A& a):A(){arb_set(p,a.p);}
 A& operator=(const A&a){arb_set(p,a.p);return *this;}
 ~A(){_arb_vec_clear(p,1);}
 operator ptr()const{return p;}
};
void mul(A&c,const A&a,const A&b){arb_mul(c,a,b,prec);}
void add(A&c,const A&a,const A&b){arb_add(c,a,b,prec);}
void sub(A&c,const A&a,const A&b){arb_sub(c,a,b,prec);}
void scale(A&c,const A&a,unsigned long v){arb_mul_ui(c,a,v,prec);}
void divi(A&c,const A&a,unsigned long v){arb_div_ui(c,a,v,prec);}
void plusprod(A&c,const A&a,const A&b){arb_addmul(c,a,b,prec);}
struct Node { A x,w[M+1]; };
struct Rectangle { int m0,m1,n0,n1,L; };
void node(Node& a,int j,int L,int extent,bool first) {
 A s,z,t,u,v,one,wt,b,cap;
 arb_set_si(one,1);
 arb_hypgeom_legendre_p_ui_root(z,wt,L,j,prec);
 add(z,z,one); divi(z,z,2); divi(wt,wt,2);
 sub(t,one,z); scale(s,t,3); add(s,s,one);
 mul(u,z,z); mul(s,s,u); mul(a.x,s,z);
 scale(t,t,12); mul(t,t,u); mul(wt,wt,t);
 if(first) {
  // First time ranges from 1 to T=10^14.
  scale(cap,one,99999999999999UL); divi(cap,cap,100000000000001UL);
  mul(a.x,a.x,cap); mul(wt,wt,cap);
 }
 add(b,one,a.x); mul(b,b,wt);
 sub(v,one,a.x); add(u,one,a.x); mul(v,v,u);
 for(int i=1;i<=extent;i++) { a.w[i]=b; mul(b,b,v); }
}

struct Pair {
 int m,n;
 A coeff[H+1];
 Pair(int mm,int nn):m(mm),n(nn) {
  for(int k=0;k<=std::min(m,n);k++) {
   A& a=coeff[k]; arb_set_si(a,k%2?1:-1);
   for(int h:{m-2,n-3,n+m-2*k-2}) for(int j=h;j>0;j-=2) scale(a,a,j);
   for(int h:{m-k,n-k,k}) for(int j=1;j<=h;j++) divi(a,a,j);
  }
 }
};

A sum(Rectangle R) {
 const int L=R.L;
 std::vector<Node> X(L),Y(L);
 for(int j=0;j<L;j++) { node(X[j],j,L,R.m1,true); node(Y[j],j,L,R.n1,false); }
 std::vector<Pair> pairs;
 for(int m=R.m0;m<=R.m1;m+=2)
  for(int n=R.n0;n<=R.n1;n+=2) pairs.emplace_back(m,n);
 std::vector<A> rows(L);
 auto row=[&](int j) {
  A one,xy,q,inv,U,V,u,v,kpart,r,d,a,b,c,f,z,P,Q,t,h,qpower[H+1],HH[H+1],K2[H+1],shift[H+1];
  arb_set_si(one,1); qpower[0]=one;
  A& x=X[j].x;
  for(int l=0;l<L;l++) {
   A& y=Y[l].x;
   mul(xy,x,y); add(q,one,xy); arb_inv(inv,q,prec);
   sub(U,one,x); mul(U,U,inv); add(V,one,y); mul(V,V,inv);
   mul(h,U,V); mul(t,h,q); sub(b,U,V);
   mul(a,inv,inv);
   for(int k=0;k<=std::min(R.m1,R.n1);k++) {
    if(k) mul(qpower[k],qpower[k-1],a);
    scale(HH[k],h,3*k*k); scale(K2[k],t,k*k); scale(shift[k],b,k);
   }
   for(const Pair& e:pairs) {
    scale(u,x,e.m); scale(v,y,e.n); add(P,u,v); add(P,P,one);
    mul(u,u,V); mul(v,v,U); sub(Q,v,u);
    arb_set_si(t,e.m*e.n); arb_set_si(z,0);
    for(int k=0;k<=std::min(e.m,e.n);k++) {
     // K = mn+k(nyU-mxV)-k^2 qUV, D = 1+mx+ny+xy(K+k(U-V)).
     scale(a,Q,k); sub(b,a,K2[k]); add(kpart,t,b);
     add(c,kpart,shift[k]); mul(d,xy,c); add(d,d,P);
     arb_inv(r,d,prec); mul(f,r,r); mul(f,f,r);
     scale(a,kpart,2); plusprod(a,HH[k],r); mul(a,a,f); mul(a,a,qpower[k]);
     plusprod(z,a,e.coeff[k]);
    }
    mul(f,X[j].w[e.m],Y[l].w[e.n]); plusprod(rows[j],f,z);
   }
  }
 };
 const char* env=std::getenv("AB_WORKERS");
 int workers=std::clamp(env?std::atoi(env):1,1,L);
 std::vector<std::thread> pool;
 for(int i=0;i<workers;i++) pool.emplace_back([&,i]{
  for(int h=i;h<L;h+=workers) row(h);
 });
 for(auto& worker:pool) worker.join();
 A total; for(const A& v:rows) add(total,total,v);
 scale(total,total,2);
 return total;
}
int main() {
 for(const Rectangle& rect:std::vector<Rectangle>{{1,111,2,28,184},{113,255,2,6,148},{1,7,30,224,148}}) {
  A x=sum(rect);
  arb_printn(x,34,0); puts(""); std::fflush(stdout);
 }
}
