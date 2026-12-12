#include <bits/stdc++.h>
using namespace std;
extern "C" int check(int n, int *J, int *M, long long *h, int cap, int *out){
 int count=0;long long top=*max_element(h,h+n);
 vector<vector<int>> subs(n);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j && J[i*n+j]==i)subs[i].push_back(j);
 vector<int> ord(n);iota(ord.begin(),ord.end(),0);
 sort(ord.begin(),ord.end(),[&](int a,int b){return subs[a].size()<subs[b].size();});
 vector<long long> cm(n);
 vector<int> menu;
 for(int a=1;a<n;a++)for(int b=a+1;b<n;b++){
  int ab=J[a*n+b];long long mi=h[a]+h[b]-h[ab];
  if(mi<=h[M[a*n+b]])continue;
  menu.clear();
  for(int c:ord){
   long long u=h[J[a*n+c]]+h[J[b*n+c]]-h[J[ab*n+c]]-h[c];
   cm[c]=u;
   if(u>=mi)continue;
   bool skip=false;
   for(int t:subs[c])if(cm[t]<=u){skip=true;break;}
   if(skip)continue;
   long long z=mi-u-h[c]+top;
   for(int d:menu)if(cm[d]+h[d]<z && cm[d]+h[d]+top-h[J[c*n+d]]<z){
    out[4*count]=a;out[4*count+1]=b;out[4*count+2]=c;out[4*count+3]=d;
    if(++count>=cap)return count;
   }
   menu.push_back(c);
  }
 }
 return count;
}
