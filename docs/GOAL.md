# 工程目标

以原始上游 [cordis-rocq](https://github.com/alpha-beta-eta/cordis-rocq) 的机械化生命周期语义为基础，
交付可在实际 Cordis 应用中采用的 correctness-by-construction 工具链。
`cordis-safe` 提供构造 API 和运行时。`eslint-plugin-cordis` 提供独立分析器、ESLint 规则和 CLI。
研究与复现材料由 `cordis-research` 维护。形式化通过固定版本的上游子模块使用，并跟进 fork 的原始上游。

## 命令式 TypeScript，声明式生命周期语义

组件的公开编写方式是普通 TypeScript 函数。开发者可以使用变量、局部可变数据、条件、循环、
高阶函数和普通帮助函数，通过类型化且符合业务领域的 capability 描述效果。
组件函数根据配置与依赖视图计算效果描述。服务注册记录贡献，真实资源通过显式 driver 边界获取和释放。

将现有 `program` 指令序列作为生命周期 IR。组件函数经 elaboration 生成 IR，走共享准入检查，再由
运行时解释和撤销。依赖代际和可选服务的变化驱动完整 episode 的撤销与重建。第三方可定义可组合的领域 capability。

生成程序的有限性、访问权限、依赖排序和完整提供由构造与准入检查保证。组件函数本身的终止性、
纯度和环境读取需要独立的静态证据或受控执行语义。输出有限的 IR 只验证输出层。
无法确认的程序保留 `Unknown`，严格认证拒绝此类结果。外部 driver 的正确释放有独立契约和验证。
[组件 elaboration 决策](adr/0004-elaborate-component-functions.md)

## 交付验收

- 将生命周期安全、次序、终止与落定、精确恢复、合流和静态装配，以及适用扩展逐项对应到上游定义、
  定理、必要前提和工程入口，并记录实现精化与证据范围。
- 让普通 TypeScript 组件通过 capability 构造实际应用效果，并验证服务代际切换、热重载、竞争、
  错误回滚及卸载恢复。用报告中的真实宿主反例和正向对照检验工程价值。
- 维持固定版本的形式化门禁，使用机器证明、逐步参考回放和工程回归验证各自覆盖的保证。
- 交付标准构建、类型检查、测试、CI、独立安装和迁移说明。
  [报告验收矩阵](guarantees/limitations.md#practical-acceptance-from-the-dsh-report)
