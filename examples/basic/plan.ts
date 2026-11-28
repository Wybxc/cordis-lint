import { definePlan } from 'cordis-safe'

export const plan = definePlan({
  components: {
    catalog: {
      requires: [],
      provides: ['catalog'],
      program: [{ op: 'provide', key: 'catalog' }],
    },
    docs: {
      requires: ['catalog'],
      provides: [],
      program: [{ op: 'put', key: 'catalog', slot: 'docs', value: '/docs' }],
    },
  },
})
