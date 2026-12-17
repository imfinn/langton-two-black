// The impact view is the complete HTML index. Move the same links into the
// other views so the copy, reading order and keyboard order stay together.
(() => {
  const cards = [...document.querySelectorAll('.guide')];
  const original = new Map(cards.map(card => [card, card.parentElement]));
  const views = [...document.querySelectorAll('.jumps')].map(nav => {
    const name = nav.dataset.view;
    const panel = document.getElementById(name + '-view');
    const link = document.querySelector('.chooser a[href="#' + name + '"]');
    return { name, panel, link, nav };
  });

  function showView() {
    const target = document.getElementById(location.hash.slice(1));
    const next = views.find(view => view.link.hash === location.hash || view.panel.contains(target))
      || (!location.hash && views[0]);
    if (!next || !next.panel.hidden) return;

    const { name, panel } = next;
    if (name === 'impact') {
      for (const card of cards) original.get(card).append(card);
    } else {
      const group = name === 'topics' ? 'topic' : 'scope';
      const order = group + 'Order';
      const sorted = [...cards].sort((a, b) => a.dataset[order] - b.dataset[order]);
      for (const card of sorted) {
        document.getElementById(card.dataset[group]).querySelector('.cards').append(card);
      }
    }
    for (const view of views) {
      view.nav.hidden = view.panel.hidden = view !== next;
      if (view === next) view.link.setAttribute('aria-current', 'true');
      else view.link.removeAttribute('aria-current');
    }

    // A direct link such as #paint can land in a previously hidden section.
    if (panel.contains(target)) {
      target.tabIndex = -1;
      target.focus({ preventScroll: true });
      target.scrollIntoView({ behavior: 'instant' });
    }
  }

  for (const element of document.querySelectorAll('[data-enhanced]')) element.hidden = false;
  window.addEventListener('hashchange', showView);
  showView();
})();
