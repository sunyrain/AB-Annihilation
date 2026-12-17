// Tensor Gauss--Legendre quadrature for Appendix C. 64-bit FLINT.
// Linux uses OpenMP. Other C++17 builds use a fixed set of worker threads.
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
constexpr int M=127,N=32,L=232,prec=176;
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
void root(A&c,const A&a){arb_sqrt(c,a,prec);}
struct Node{ A x,w[M+1]; };
void node(Node& a,int h,int l){
 A s,z,t,d,v,one,wt,p,b;
 arb_set_si(one,1); arb_hypgeom_legendre_p_ui_root(z,wt,L,h,prec);
 add(z,z,one); divi(z,z,2); divi(wt,wt,2);
 sub(t,one,z); scale(s,t,l);add(s,s,one);
 scale(d,t,l*(l+1));for(int i=1;i<l;i++)mul(d,d,z);
 for(int i=0;i<l;i++)mul(s,s,z);
 sub(a.x,one,s);
 add(v,one,a.x);mul(p,s,v);root(b,p);mul(p,b,p);
 root(b,v);mul(b,b,wt);mul(b,b,d);
 if(l==4){root(v,p);mul(b,b,v);}
 for(int m=l/2;m<=(l==2?M:N);m+=2){a.w[m]=b;mul(b,b,p);}
}
A coef[M+1][N+1][N+1];
void init(){
 for(int m=1;m<=M;m+=2)for(int n=2;n<=N;n+=2)for(int k=0;k<=m&&k<=n;k++){
  A &a=coef[m][n][k];arb_set_si(a,k%2?1:-1);
  for(int h:{m-2,n-3,n+m-2*k-2})for(int j=h;j>0;j-=2)scale(a,a,j);
  for(int h:{m-k,n-k,k})for(int j=1;j<=h;j++)divi(a,a,j);
 }
}
int main(){
 init();std::vector<Node> X(L),Y(L);std::vector<A> sums(L);
 for(int h=0;h<L;h++){node(X[h],h,2);node(Y[h],h,4);}
 auto row = [&](int h){
  A one,xy,q,qinv,g,r,d,kp,H,dx,dy,U,V,a,b,c,f,z,factor,powq[N+1],hh[N+1],u[N+1],v[N+1],dxi[M+1],dyj[N+1];
  arb_set_si(one,1);powq[0]=one;
  A &x=X[h].x;sub(dx,one,x);
  for(int i=0;i<=M;i++){scale(a,x,i);add(dxi[i],one,a);}
  for(int l=0;l<L;l++){
   A &y=Y[l].x; add(dy,one,y); mul(xy,x,y);add(q,one,xy);arb_inv(qinv,q,prec);
   mul(U,dx,qinv);mul(V,dy,qinv);mul(H,U,V);root(g,qinv);mul(g,g,qinv);
   for(int k=0;k<=N;k++){
    if(k)mul(powq[k],powq[k-1],g);
    scale(hh[k],H,k*k);scale(u[k],U,k);scale(v[k],V,k);
    scale(a,y,k);add(dyj[k],one,a);
   }
   for(int m=1;m<=M;m+=2)for(int n=2;n<=N;n+=2){
    arb_set_si(z,0);
    for(int k=0;k<=n&&k<=m;k++){
     int i=m-k,j=n-k;
     scale(a,u[k],i);scale(b,v[k],j);add(kp,a,b);arb_set_si(c,i*j);add(kp,kp,c);
     mul(d,dxi[i],dyj[j]);mul(a,x,v[k]);plusprod(d,a,dyj[j]);
     mul(b,y,u[k]);plusprod(d,b,dxi[i]);
     arb_inv(r,d,prec);root(a,r);mul(b,r,r);mul(f,a,b);
     mul(a,hh[k],r);scale(b,a,5);scale(c,kp,3);add(a,b,c);
     mul(b,a,f);mul(c,b,powq[k]);plusprod(z,c,coef[m][n][k]);
    }
    mul(factor,X[h].w[m],Y[l].w[n]);plusprod(sums[h],z,factor);
   }
  }
 };
 #ifdef _OPENMP
 #pragma omp parallel for schedule(dynamic)
 for(int h=0;h<L;h++) row(h);
 #else
 const char* env=std::getenv("AB_WORKERS");
 int workers=std::clamp(env?std::atoi(env):8,1,L);
 std::vector<std::thread> pool;
 for(int i=0;i<workers;i++) pool.emplace_back([&,i]{
  for(int h=i;h<L;h+=workers) row(h);
 });
 for(auto& worker:pool) worker.join();
 #endif
 A out;for(const A&a:sums)add(out,out,a);
 scale(out,out,3);divi(out,out,4);
 arb_printn(out,45,0);puts("");
}
