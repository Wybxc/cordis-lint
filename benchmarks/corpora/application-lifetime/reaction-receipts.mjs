import assert from 'node:assert/strict'

export function captureDshAttachments({ trace, chronology, attachments }) {
  assert.equal(attachments.length, 3)
  assert.deepEqual(
    chronology.filter(({ kind }) => kind === 'lifecycle').map(({ event }) => event),
    trace,
  )
  function exactly(predicate, description) {
    const matches = trace.filter(predicate)
    assert.equal(matches.length, 1, description)
    return matches[0]
  }
  function ordered(events) {
    const offsets = events.map((event) => trace.indexOf(event))
    assert.ok(
      offsets[0] >= 0 && offsets.every((offset, index) => !index || offsets[index - 1] < offset),
    )
    return offsets
  }
  const endpoint = (generation) => {
    const begin = exactly(
      (e) => e.kind === 'begin' && e.generation === generation,
      'exact endpoint generation',
    )
    const root = exactly(
      (e) => e.kind === 'root' && e.instance === begin.instance,
      'exact endpoint instance',
    )
    const declare = exactly(
      (e) => e.kind === 'declare' && e.component === root.component,
      'exact endpoint definition',
    )
    const published = exactly(
      (e) => e.kind === 'publish' && e.generation === generation,
      'published endpoint',
    )
    const close = exactly((e) => e.kind === 'close' && e.generation === generation, 'closed endpoint')
    const clean = exactly(
      (e) => e.kind === 'clean' && e.generation === generation,
      'endpoint cleanup eligibility',
    )
    const finish = exactly(
      (e) => e.kind === 'finish' && e.generation === generation,
      'finished endpoint',
    )
    return { root, begin, declare, published, close, clean, finish }
  }
  const captures = attachments.map((expected, index) => {
    const attach = exactly(
      (event) => event.kind === 'attach-reaction' && event.instance === expected.instance,
      'actual retained attachment receipt',
    )
    assert.deepEqual(attach, expected)
    const owner = endpoint(attach.owner)
    const subject = endpoint(attach.subject)
    assert.notEqual(attach.owner, attach.subject)
    const reaction = owner.declare.reactions[attach.edge]
    assert.equal(reaction.component, attach.component)
    assert.equal(reaction.service, attach.service)
    const provides = exactly(
      (e) => e.kind === 'provide' && e.generation === attach.subject && e.service === attach.service,
      'subject physical binding',
    )
    const projection = exactly(
      (e) => e.kind === 'projection' && e.projection === reaction.projection,
      'declared attachment projection',
    )
    assert.equal(projection.service, attach.service)
    const declaration = exactly(
      (e) => e.kind === 'declare' && e.component === attach.component,
      'declared restriction target',
    )
    assert.deepEqual(declaration.dependencies, [[attach.service, false, false]])
    assert.deepEqual(declaration.projectionGrants, { projections: [projection.projection], bases: [] })
    const begin = exactly(
      (e) => e.kind === 'begin' && e.instance === attach.instance,
      'exact reaction instance',
    )
    assert.deepEqual(begin.view, [[attach.service, attach.subject]])
    assert.ok(![attach.owner, attach.subject].includes(begin.generation))
    const published = exactly(
      (e) => e.kind === 'publish' && e.generation === begin.generation,
      'published reaction',
    )
    const lease = exactly(
      (e) => e.kind === 'own' && e.generation === begin.generation && e.resource === 'sync-resource',
      'exact restriction disposer ownership',
    )
    const clean = exactly(
      (e) => e.kind === 'clean' && e.generation === begin.generation,
      'reaction cleanup eligibility',
    )
    const claim = exactly(
      (e) => e.kind === 'claim' && e.generation === begin.generation && e.token === lease.token,
      'claim of exact restriction disposer',
    )
    const undo = exactly(
      (e) => e.kind === 'undo' && e.generation === begin.generation && e.token === lease.token,
      'acknowledged exact restriction disposer',
    )
    const finish = exactly(
      (e) => e.kind === 'finish' && e.generation === begin.generation,
      'finished reaction',
    )
    const remove = exactly(
      (e) => e.kind === 'remove' && e.instance === attach.instance,
      'removed reaction',
    )
    const close = exactly(
      (e) => e.kind === 'close' && e.generations.includes(begin.generation),
      'one reaction close',
    )
    const first = [subject, owner, owner][index]
    assert.equal(close, first.close)
    ordered([owner.published, attach, owner.close])
    ordered([provides, subject.published, attach, subject.close])
    for (const end of [owner, subject]) ordered([finish, end.clean, end.finish])
    const both = index === 2 ? [subject.close] : []
    const offsets = ordered([
      attach,
      begin,
      lease,
      published,
      close,
      ...both,
      clean,
      claim,
      undo,
      finish,
      remove,
    ])
    return {
      attach,
      owner,
      subject,
      projection,
      declaration,
      begin,
      lease,
      close,
      clean,
      claim,
      undo,
      finish,
      remove,
      offsets,
    }
  })
  const [alpha, beta, replacement] = captures
  assert.equal(alpha.attach.owner, beta.attach.owner)
  assert.notEqual(alpha.attach.subject, beta.attach.subject)
  assert.equal(alpha.attach.edge, beta.attach.edge)
  assert.equal(alpha.attach.edge, replacement.attach.edge)
  assert.equal(alpha.attach.component, replacement.attach.component)
  ordered([beta.subject.published, alpha.attach, beta.subject.close])
  ordered([alpha.subject.published, beta.attach, alpha.subject.close])
  for (const field of ['owner', 'subject']) {
    assert.equal(alpha[field].root.root, replacement[field].root.root)
    assert.notEqual(alpha[field].begin.generation, replacement[field].begin.generation)
    ordered([alpha[field].finish, replacement[field].begin, replacement.attach])
  }
  return captures
}
