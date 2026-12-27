"use strict";
// The finite-time bound is max(0,800T - 1497)/600. Round down to preserve ≥.
const byId = (id) => document.getElementById(id);
function updateBound() {
  const t = Number(byId("horizon").value);
  const n = Math.max(0, 800 * t - 1497);
  const lower = (denom) => (Math.floor(1000 * n / denom) / 1000).toFixed(3);
  byId("example").textContent = n === 0
    ? "At T = " + t + " the bound is zero. It gives no positive minimum for this horizon."
    : "At T = " + t + " the expected count is at least " + lower(600) + ".";
  byId("time").value = String(t);
  byId("cost").value = lower(600);
  byId("rate").value = lower(600 * t);
  const x = 42 + 508 * t / 60;
  const y = 176 - n / 300;
  byId("guide").setAttribute("d", "M" + x + " 176V" + y);
  byId("sample").setAttribute("cx", x);
  byId("sample").setAttribute("cy", y);
}
byId("horizon").addEventListener("input", updateBound);
byId("range").hidden = false;
updateBound();
