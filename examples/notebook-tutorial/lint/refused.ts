import { defineComponent } from 'cordis-safe'

export const ExitNotice = defineComponent({ name: 'unowned exit notice' }, () => {
  process.on('beforeExit', () => {
    console.log('Goodbye from the notebook.')
  })
})
