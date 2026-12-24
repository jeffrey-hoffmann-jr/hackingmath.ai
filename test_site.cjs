// Smoke-test every generated page in a real Chromium browser.
const {chromium}=require('playwright');
const assert=require('node:assert/strict');
const fs=require('node:fs'),path=require('node:path');
(async()=>{
 const browser=await chromium.launch({headless:true,executablePath:process.env.CHROMIUM_PATH || undefined});
 const pages=fs.readdirSync('dist',{recursive:true}).filter(p=>p.endsWith('index.html'));
 try{
  for(const width of [390,1280]){
   const page=await browser.newPage({viewport:{width,height:900}});
   const errors=[];
   page.on('pageerror',e=>errors.push(String(e)));
   page.on('response',r=>{if(r.url().startsWith('http://127.0.0.1:8765/')&&r.status()>=400)errors.push(r.status()+' '+r.url());});
   for(const file of pages){
    errors.length=0;
    const r=await page.goto('http://127.0.0.1:8765/'+file,{waitUntil:'networkidle'});
    assert.equal(r.status(),200,file);
    assert(await page.locator('main h1').count(),file+' missing heading');
    const overflow=await page.evaluate(()=>document.documentElement.scrollWidth>window.innerWidth+2);
    assert(!overflow,file+' horizontal page overflow at '+width);
    if(file==='papers/001/learn/index.html'){
     for(const [v,n] of [['cube',2],['switch',2],['bad',4]]){
      await page.locator('#switch-select').selectOption(v);
      assert((await page.locator('#switch-demo output').innerText()).includes('Maximum differential count: '+n+'.'));
     }
    }
    if(file==='papers/002/learn/index.html'){
     for(const [v,expected] of [['singular','P₀ = 8192; P₁ = 8192'],['balanced','P₀ = 0; P₁ = 0'],['witness','P₀ = 0; P₁ = 0'],['six','P₀ = 0; P₁ = 1']]){
      await page.locator('#corr-select').selectOption(v);
      assert((await page.locator('#correlation-demo output').innerText()).includes(expected));
     }
    }
    if(file==='papers/001/manuscript/index.html'){
     assert(await page.locator('math').count()>0);
     assert(await page.locator('#theorem-1').count());
     assert(await page.locator('#section-8').count());
     const toc=page.locator('details.toc');
     assert(await toc.getAttribute('open')!==null);
     await toc.locator('summary').click();
     assert(await toc.getAttribute('open')===null);
     await toc.locator('summary').click();
     assert(await toc.getAttribute('open')!==null);
    }
    if(file==='papers/002/manuscript/index.html'){
     for(const id of ['theorem-1','theorem-2','theorem-3','section-8'])
      assert.equal(await page.locator('#'+id).count(),1,'missing or duplicate '+id);
     assert.equal(await page.locator('meta[name="citation_publication_date"]').getAttribute('content'),'2026/12/24');
     assert(await page.locator('math').count()>0);
    }
    if(file==='papers/002/verification/index.html'){
     assert.equal(await page.locator('tbody tr').count(),6);
     assert((await page.locator('main').innerText()).includes('finiteTheorem3'));
     assert.equal(await page.locator('a[href*="/actions/runs/51494573586"]').count(),1);
    }
    assert.deepEqual(errors,[],file+' browser errors');
    console.log('PASS browser',width,file);
   }
   await page.close();
  }
 }finally{await browser.close();}
})().catch(e=>{console.error(e);process.exit(1);});
