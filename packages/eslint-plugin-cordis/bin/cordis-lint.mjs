#!/usr/bin/env node
import { main } from '../lib/cli/main.js'

process.exitCode = main(process.argv.slice(2))
