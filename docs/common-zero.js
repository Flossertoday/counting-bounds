"use strict";

// Slice y = 0 of the planar densities, multiplied by pi.
// The click is at (a, 0). Its normalizing constant is 1 + a².
const densityPaths = (a=0) => {
 const before=[], after=[];
 // Include the exact zero for every probe position on the 0.05 grid.
 for(let j=0;j<=120;j++){
  const x=(j-60)/20, g=Math.exp(-x*x), r=1+a*a, u=266+76*x;
  for(const [p,y] of [[before,g],[after,((x-a)**2)*g/r]]){
   p.push((j===0?'M':'L')+u.toFixed(2)+' '+(217-177*y).toFixed(2));
  }
 }
 return {before:before.join(''),after:after.join(''),probe:266+76*a};
};
const degreeBars = (n=2, left=36,right=496) => {
 const step=(right-left)/(n+1),margin=step*.5, width=Math.min(step*.68,84);
 const rows=[];
 let coeff=1;
 for(let i=0;i<=n;i++){
  rows.push(coeff);
  coeff=coeff*(n-i)/(i+1);
 }
 const scale=113/Math.max(...rows);
 return rows.map((c,j)=>{
  const x=left+margin+j*step,h=c*scale,y=165-h,cut=j===0||j===n;
  return `<g class="${cut?'cut':'kept'}" transform="translate(${x} 0)"><rect x="${-width/2}" y="${y}" width="${width}" height="${h}"/><text y="${y-12}">${c}</text><text class="tick" y="191">${j}</text></g>`;
 }).join('');
};

function formatNumber(x) {
  return x.toFixed(2).replace("-", "−");
}

function updateProbe() {
  const a = Number(document.getElementById("offset").value);
  const {after, probe} = densityPaths(a);
  const r = 1 + a * a;
  document.getElementById("after-curve").setAttribute("d", after);
  document.getElementById("after-wash").setAttribute("d", after + "L494 217Z");
  document.getElementById("probe").setAttribute("transform", "translate(" + probe + " 0)");
  document.getElementById("a-value").value = formatNumber(a);
  document.getElementById("r-value").textContent = formatNumber(r);
  document.getElementById("s-value").textContent = (1 - 0.5 / (r * r)).toFixed(3);
  document.getElementById("curve-desc").textContent =
    "A slice through the Gaussian. The updated area density is zero at x = " + formatNumber(a) + ".";
}

function updateDegree(value) {
  const n = Math.min(8, Math.max(2, value));
  const total = 2 ** n;
  document.getElementById("degree").value = n;
  document.getElementById("decrease").disabled = n === 2;
  document.getElementById("increase").disabled = n === 8;
  document.getElementById("weight-bars").innerHTML = degreeBars(n);
  document.getElementById("parts").textContent = total;
  document.getElementById("percent").textContent = (200 / total) + "%";
  document.getElementById("weight-desc").textContent =
    "At degree " + n + " the excluded end coefficients account for 2 out of " + total + " parts.";
}

document.getElementById("offset").addEventListener("input", updateProbe);
document.getElementById("center").addEventListener("click", () => {
  document.getElementById("offset").value = "0";
  updateProbe();
});
for (const [button, step] of [["decrease", -1], ["increase", 1]]) {
  document.getElementById(button).addEventListener("click", () => {
    updateDegree(Number(document.getElementById("degree").value) + step);
  });
}
updateProbe();
updateDegree(2);
document.documentElement.classList.add("interactive");
