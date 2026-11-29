"""Independent multiset-count DP; no partition solver calls."""
def count(n, lower, m):
    s=m*m-n*lower
    if s<0: return (0,0)
    # For each path order x, allow arbitrarily many copies, tracking excess,
    # number of paths, and B_m sum capped at m+1.
    dp=[{} for _ in range(n+1)]
    dp[0][0,0]=1
    for d in range(s+1):
        x=lower+d
        b=next((t for t in range(1,m+1) if t%2==x%2 and x<=t*(2*m-t)),m+1)
        for k in range(1,n+1):
            for (q,c),v in dp[k-1].items():
                if q+d<=s:
                    key=(q+d,min(m+1,c+b))
                    dp[k][key]=dp[k].get(key,0)+v
    return sum(v for (q,c),v in dp[n].items() if q==s),dp[n].get((s,m+1),0)

if __name__=='__main__':
    for n,l,ms in [(8,56,range(22,25)),(9,68,range(25,28)),(9,78,range(27,29))]:
        for m in ms:
            t,i=count(n,l,m)
            print(f'n={n} lower={l} m={m} total={t} impossible={i} expected_burnable={t-i}')
