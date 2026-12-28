const links = [...document.querySelectorAll('.masthead nav a[href^="#"]')];
const positions = links.map(link => document.querySelector(link.hash));

const contents = document.querySelector('#findings');
document.querySelector('.masthead a[href="#findings"]').addEventListener('click', () => {
  contents.open = true;
});
if (location.hash === '#findings') contents.open = true;

function markLocation() {
  // Keep the final section active even on screens taller than its text.
  const atEnd = window.scrollY + window.innerHeight >= document.documentElement.scrollHeight - 2;
  const passed = positions.filter(node => node.getBoundingClientRect().top < 135);
  const current = atEnd ? links.length - 1 : Math.max(passed.length - 1, 0);
  links.forEach((link, index) => {
    if ((index === current) === link.hasAttribute('aria-current')) return;
    if (index === current) link.setAttribute('aria-current', 'location');
    else link.removeAttribute('aria-current');
  });
}
window.addEventListener('scroll', markLocation, { passive: true });
window.addEventListener('resize', markLocation);
window.addEventListener('pageshow', markLocation);
markLocation();

const experiment = document.querySelector('#experiment');
const descriptions = {
  3: 'The deadline reads as zero. Address 12 is out of reach.',
  4: 'Address 12 is now in reach. The deadline still reads as zero.',
  5: 'The deadline reads as 16, and the verifier can reach address 12.'
};
function showWidth() {
  const width = Number(experiment.querySelector('input:checked').value);
  const capacity = 2 ** width;
  const deadline = 16 % capacity;
  document.querySelector('#binary').textContent = deadline.toString(2).padStart(width, '0');
  document.querySelector('#read').textContent = String(deadline);
  document.querySelector('#range').textContent = '0–' + (capacity - 1);
  document.querySelector('#explanation').textContent = descriptions[width];
}
experiment.addEventListener('change', showWidth);
experiment.hidden = false;
showWidth();
