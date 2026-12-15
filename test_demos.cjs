// Exercise actual demo script with a minimal DOM adapter; browser testing is separate.
const fs=require('fs'),vm=require('vm'),assert=require('assert');
const src=fs.readFileSync(__dirname+'/assets/demo.js','utf8');
for(const [id,choices] of [['#switch-demo',['cube','switch','bad']],['#correlation-demo',['singular','balanced','witness','six']]]){
 let callback;const select={value:choices[0],addEventListener:(event,fn)=>{assert.equal(event,'change');callback=fn;}};const output={textContent:''};
 const demo={querySelector:(tag)=>tag==='select'?select:output};const document={querySelector:(s)=>s===id?demo:null};
 vm.runInNewContext(src,{document});for(const val of choices){select.value=val;callback();console.log(id,val,output.textContent);if(id==='#switch-demo')assert(output.textContent.includes(`Maximum differential count: ${val==='bad'?4:2}.`));else if(val==='six')assert(output.textContent.includes('P₀ = 0; P₁ = 1'));else assert(output.textContent.includes(val==='singular'?'P₀ = 8192; P₁ = 8192':'P₀ = 0; P₁ = 0'));}
}
console.log('All seven scripted demo outcomes passed.');
