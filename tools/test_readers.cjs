const {chromium}=require('playwright')
const path=require('node:path'),{pathToFileURL}=require('node:url')
const assert=require('node:assert/strict')
;(async()=>{
 const browser=await chromium.launch({channel:process.env.ROTATING_BROWSER||undefined,headless:true,args:['--disable-background-networking','--disable-sync','--no-first-run']})
 try{
 const cx=await browser.newContext({viewport:{width:1366,height:858},locale:'zh-CN',offline:true,deviceScaleFactor:1})
 const p=await cx.newPage();p.setDefaultTimeout(8000)
 const errors=[];const remote=[]
 p.on('pageerror',e=>errors.push(String(e)));p.on('request',r=>{if(r.url().startsWith('http'))remote.push(r.url())})
 const url=f=>pathToFileURL(path.resolve(__dirname,'..',f)).href
 const shot=async name=>{
  if(process.env.ROTATING_SCREENSHOTS)await p.screenshot({path:path.join(process.env.ROTATING_SCREENSHOTS,name+'.png')})
 }
 const overflow=async()=>p.evaluate(()=>document.documentElement.scrollWidth>innerWidth+1)
 await p.goto(url('catalog/search.html'))
 assert.equal(await p.locator('#name').innerText(),'Rotating.all_dimensions')
 assert.equal(await p.locator('#list button').count(),35)
 assert.equal(await overflow(),false)
 await shot('catalog-open')
 await p.fill('#query','临界带宽')
 await p.locator('.hit').filter({hasText:'input_limit'}).first().click()
 await p.waitForFunction(()=>document.querySelector('#name').textContent.endsWith('input_limit'))
 await p.locator('#route').click()
 assert.equal(await p.locator('#edges button').first().innerText(),'01 Rotating.all_dimensions')
 assert.ok(await p.locator('#edges button').count()>1)
 await p.locator('#used').click()
 assert.ok(await p.locator('#edges button').count()>0)
 await p.locator('#edges button').first().click()
 await p.locator('#lang').click()
 await p.waitForFunction(()=>document.documentElement.lang==='en')
 await p.fill('#query','ScatteringTest.rejected')
 await p.press('#query','Enter')
 await p.waitForFunction(()=>document.querySelector('#name').textContent==='ScatteringTest.rejected')
 assert.ok((await p.locator('#links a').first().getAttribute('href')).includes('check/Match.lean'))
 assert.equal(await p.locator('#route').isVisible(),false)
 await p.locator('#thms').check()
 await p.fill('#query','')
 await p.selectOption('#scope','Match')
 assert.ok((await p.locator('#list button').count())>0)
 await p.locator('#clear').click()
 await p.locator('#key').click()
 assert.equal(await p.locator('#list button').count(),60)
 await p.locator('#more').click()
 assert.equal(await p.locator('#list button').count(),120)
 await p.fill('#query','FPW.stripProduct.eq_1')
 await p.locator('.hit').first().click()
 assert.ok((await p.locator('#dup').innerText()).length)
 await p.setViewportSize({width:375,height:812})
 await p.fill('#query','critical width');await p.press('#query','Enter')
 await p.waitForFunction(()=>document.querySelector('#name').textContent.endsWith('input_limit'))
 await p.locator('#route').click();await shot('catalog-small')
 assert.equal(await overflow(),false)
 await p.locator('#lang').click();await p.locator('#clear').click();await p.evaluate(()=>scrollTo(0,0))
 assert.equal(await overflow(),false)
 await shot('catalog-small-top')
 assert.deepEqual(remote,[]);assert.deepEqual(errors,[])
 console.log('Offline search passed. No remote requests. Chinese and English. Desktop and 375px.')

 await p.setViewportSize({width:1366,height:858})
 await p.goto(url('docs/lab.html'))
 const set=async (k,v)=>{await p.locator('#input-'+k).fill(String(v))}
 const read=async()=>await p.locator('#number').innerText()
 await shot('lab-start')
 assert.equal(await overflow(),false);assert.equal(await read(),'-0.01')
 await p.locator('#body-1').click()
 await set('R',8);await set('tilt',60);await set('n',4)
 assert.equal(await read(),'0')
 await p.locator('#tab-1').click()
 for(let i of [0,12,25,31,50,75,81,100]){
   await set('t',i)
   for(let x of [205,221,244,250,275,300,389]){
    await set('x',x)
    const [a,b]=(await read()).split('=').map(Number)
    assert.equal(a,b);assert.ok(Math.abs(a-Math.cos(i*Math.PI/50)*Math.sin(x*Math.PI/100))<.000051)
   }
 }
 await p.locator('#reset').click();await shot('lab-wave')
 await p.locator('#tab-2').click();await set('m',100);await set('gap',5)
 assert.equal(await read(),'148.41')
 await set('gap',0);assert.equal(await read(),'1')
 await p.locator('#tab-3').click()
 assert.equal(await read(),'-1 / -0.3333'); await shot('lab-descent')
 for(let n=3;n<=12;n++){
  await set('n',n);await set('u',0);assert.equal(await read(),'1 / 1')
  await set('u',50)
  assert.ok((await read()).split('/').map(Number).every(Number.isFinite))
 }
 await p.locator('#reset').click()
 for(const width of [1366,800,390,320]){
  await p.setViewportSize({width,height:840})
  for(let lang=0;lang<2;lang++){
   for(let t=0;t<4;t++){
    await p.locator('#tab-'+t).click();assert.equal(await overflow(),false)
    if(width===390)await shot('lab-phone-'+lang+'-'+t)
   }
   await p.locator('#lang').click()
  }
 }
 assert.deepEqual(remote,[]);assert.deepEqual(errors,[])
 console.log('Lab passed. 4 widths, 4 chapters, 2 languages, 56 wave trials and 10 dimensions. No remote requests.')
 }finally{await browser.close()}
})().catch(e=>{console.error(e);process.exitCode=1})