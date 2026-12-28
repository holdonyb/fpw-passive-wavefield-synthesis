function checkTables() {
  // Exact checks. No floating point approximations of a direction or coefficient.
  const result={checked:[],ranks:[],controls:[],purpose:'Finite checks of the ordered polarization, trace and sphere evaluation maps only.'}
  function check(b,why){if(!b)throw Error(JSON.stringify(why))}
  const fact=k=>k<1?1n:BigInt(k)*fact(k-1)
  const total=v=>v.reduce((x,y)=>x+y,0)
  const product=v=>v.reduce((x,y)=>x*y,1n)
  function *compositions(d,n) {if(n===1){yield [d];return}for(let a=0;a<=d;a++)for(const b of compositions(d-a,n-1))yield [a,...b]}
  function *monomials(j,n){for(let d=0;d<=j;d++)yield*compositions(d,n)}
  function *grid(n,t){if(!n){yield [];return}for(let h=-t;h<=t;h++)for(const q of grid(n-1,t))yield [h,...q]}
  function signs(alpha,m) {
    const coords=alpha.flatMap((a,i)=>Array(a).fill(i))
    const vals=[]
    for (let mask=0;mask<2**m;mask++){
      let sign=1n,x=alpha.map(()=>0n)
      for (const [t,i] of coords.entries()){
        const s=(mask & (1<<t))?1n:-1n
        x[i]+=s; sign*=s
      }
      const norm2=x.reduce((a,b)=>a+b*b,0n)
      vals.push({x,sign,norm2})
    }
    return vals
  }
  for(let n=2;n<=4;n++)for(let m=0;m<=6;m++){
    const top=[...compositions(m,n)],lower=[...monomials(m,n)]
    let cases=0,zeroVectors=0,leading=0,parity=0
    for(const alpha of top){
      const vecs=signs(alpha,m)
      zeroVectors+=vecs.filter(x=>!x.norm2).length
      // All orderings of this alpha are equivalent under the mask sum.
      // m!/(prod alpha_i!) copies divide the m! factor of the raw weight.
      const den=(2n**BigInt(m))*product(alpha.map(fact))
      for(const beta of lower){
        const d=total(beta)
        if ((m-d)%2) continue
        const gap=alpha.map((a,i)=>a-beta[i]), t=(m-d)/2
        const expected=gap.some(x=>x<0||x%2)?0n:fact(t)/product(gap.map(z=>fact(z/2)))
        let atom=0n
        for (const {sign,x,norm2} of vecs){
          let term=sign*norm2**BigInt(t)
          for(let i=0;i<n;i++)term*=x[i]**BigInt(beta[i])
          atom+=term
        }
        check(atom===expected*den,{n,m,alpha,beta,atom:String(atom),expected:String(expected),den:String(den)})
        cases++
        if(d===m)leading++
      }
      for(let d=0;d<=m+1;d++) {
        const coefficient=1n+((-1n)**BigInt(m))*((-1n)**BigInt(d))
        check(coefficient===((d-m)%2?0n:2n),{m,d})
        parity++
      }
    }
    result.checked.push({n,m,basis:top.length,cases,leading,parity,zeroVectors})
  }
  // Independent rank test. Use a rational unit sphere grid and the standard monomials
  // from eliminating x_n^2. Multiply entire rows by denominator^j. Division-free
  // elimination modulo 1009. A full rank residue minor has nonzero integer determinant.
  const modulus=1009
  const choose=(n,j)=>n<j?0:Number(fact(n)/fact(j)/fact(n-j))
  for(let n=2;n<=4;n++)for(let j=0;j<=6;j++){
    const basis=[...monomials(j,n)].filter(z=>z[n-1]<2)
    const target=choose(n+j,n)-choose(n+j-2,n)
    check(basis.length===target,{n,j,target})
    const pivots=new Map(), witness=[]
    for(const y of grid(n-1,j)){
      const r=y.reduce((s,t)=>s+t*t,0)
      const denom=BigInt(1+r), nums=y.map(v=>BigInt(2*v)).concat(BigInt(1-r))
      check(nums.reduce((s,t)=>s+t*t,0n)===denom**2n,{y})
      const row=basis.map(z=>Number((product(z.map((v,i)=>nums[i]**BigInt(v)))*denom**BigInt(j-total(z)))%BigInt(modulus)))
      for(let i=0;i<row.length;i++){
        const z=row[i]
        if(z===0)continue
        if(!pivots.has(i)){
          pivots.set(i,row)
          witness.push(y)
          break
        }
        const pivot=pivots.get(i),a=pivot[i]
        // |a|,|z|,|each entry| < 1009, so every Number operation is an exact integer.
        for(let q=i;q<row.length;q++)row[q]=(row[q]*a-z*pivot[q])%modulus
      }
      if(witness.length===target)break
    }
    check(witness.length===target,{n,j,witness:witness.length,target})
    result.ranks.push({n,j,dimension:target,witness,modulus})
  }
  function words(n,d){return d?words(n,d-1).flatMap(w=>Array.from({length:n},(_,i)=>String(i)+w)):['']}
  function compatibility(n,j,k,table) {
    const value=w=>table[w]??0n
    const asymmetry=[],contraction=[]
    for(let i=0;i<=j;i++)for(const l of words(n,i)){
      if(value(l)!==value([...l].sort().join('')))asymmetry.push(l)
      if(i+2<=j){
        let err=k*k*value(l)
        for(let h=0;h<n;h++)err+=value(String(h)+String(h)+l)
        if(err!==0n)contraction.push([l,Number(err)])
      }
    }
    return {asymmetry,contraction}
  }
  for(const [name,j,t,asym,tr] of [
     ['no condition on a value',0,{'':7n},0,0],
     ['free first order',1,{'':-1n,0:2n,1:4n},0,0],
     ['trace does not imply symmetry',2,{'01':1n},1,0],
     ['symmetry does not imply trace',2,{'':1n},0,1],
     ['top degree alone misses lower trace',4,{'':1n},0,1],
     ['wrong sign',2,{'':1n,'00':9n},0,1],
     ['cosine fourth jet',4,{'':1n,'00':-9n,'0000':81n},0,0],
     ['sine third jet',3,{'0':3n,'000':-27n},0,0]]){
    const res=compatibility(2,j,3n,t)
    check(res.asymmetry.length===asym&&res.contraction.length===tr,{name,res})
    result.controls.push({name,j,...res})
  }
  return result
}
console.log(JSON.stringify(checkTables(),null,2))
