// Add a keyboard stop only when a narrow screen or zoom makes scrolling necessary.
const mathObserver = new ResizeObserver(entries => {
  for (const {target} of entries) {
    const scrolls = target.scrollWidth > target.clientWidth ||
      target.scrollHeight > target.clientHeight;
    if (scrolls && getComputedStyle(target).overflowX === 'auto') {
      target.tabIndex = 0;
    } else {
      target.removeAttribute('tabindex');
    }
  }
});
document.querySelectorAll('p:has(> math), table').forEach(el => mathObserver.observe(el));
