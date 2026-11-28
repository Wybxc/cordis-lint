import tsParser from '@typescript-eslint/parser'

export default [
  { ignores: ['formal/**', '**/lib/**', '**/coverage/**', '**/.cordis-test-*/**'] },
  {
    files: ['**/*.{js,mjs,ts}'],
    rules: {
      'no-constant-binary-expression': 'error',
      'no-debugger': 'error',
      'no-dupe-keys': 'error',
      'no-unreachable': 'error',
      'no-unused-private-class-members': 'error',
    },
  },
  {
    files: ['**/*.ts'],
    languageOptions: { parser: tsParser },
    rules: { 'no-dupe-keys': 'off' },
  },
]
