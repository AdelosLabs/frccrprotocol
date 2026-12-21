// Renders evidence pages (HTML) to PNG with headless Chromium. Usage: node shot.cjs in.html out.png [width]
const puppeteer = require(process.env.PUPPETEER_CORE || 'puppeteer-core'); // set PUPPETEER_CORE to a local copy's path if it is not installed here
(async () => {
  const [inp, out, w] = process.argv.slice(2);
  const b = await puppeteer.launch({ executablePath: '/usr/bin/chromium', args: ['--no-sandbox'] });
  const p = await b.newPage();
  await p.setViewport({ width: Number(w || 1200), height: 100, deviceScaleFactor: 2 });
  await p.goto('file://' + require('path').resolve(inp), { waitUntil: 'networkidle0' });
  await p.screenshot({ path: out, fullPage: true });
  await b.close();
})();
