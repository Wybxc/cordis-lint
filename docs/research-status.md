# 可组合生命周期编程研究记录

## 研究假设与检验

复杂应用的一类生命周期故障来自效果的归属、存活区间和撤销条件没有在接口中表达。
项目检验能否用普通 TypeScript、类型化服务、作用域与可组合代数表达这些条件，同时保留应用原有功能。
评估同时考察表达范围、正确性、开发体验和工程可用性。迁移对照应使用相同业务功能，
观察开发者要手动维护的资源和关系、源码分析的结论、实际退役行为以及运行开销。
[工程目标](GOAL.md) · [dsh 报告的验收场景](guarantees/limitations.md#practical-acceptance-from-the-dsh-report)

## 已建立的证据

| 问题                                       | 当前证据                                                                                                                                                  | 边界                                                                                       |
| ------------------------------------------ | --------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------ |
| 有序业务计算能否建立在可独立撤销的贡献之上 | 中间件以优先级和 UTF-16 键确定顺序，安装次序和分配的令牌不参与排序。Rocq 证明了有序贡献的置换不变性和重复坐标冲突的稳定性。                               | 业务结果还取决于输入、回调和宿主状态。                                                     |
| 跨退役的组合调用能否安全运行               | 整批准入固定各层的代际。联合回放检查单次 `next()`、预留层的进入或释放、以及精确确认。真实 HTTP／SQLite 对照涵盖调用 `next()` 前和等待下游期间的两种退役。 | 回放接受执行记录中的宿主结果。完整的 TypeScript 精化需要把所有相关执行路径连接到参考语义。 |
| 启动与清理能否跨阶段组合                   | 启动任务顺序获取资源，统一发布准备好的服务。实际文件句柄和 SQLite 回归覆盖迟到补偿、失败和替换。                                                          | 任意驱动的释放正确性、启动读取稳定性与终止性需要独立证据。                                 |

在受控中间件对照里，原生实现具有相同的排序、冲突和登记撤销规则。退役审计层时，
原生对照的旧请求访问了已关闭的 SQLite 连接。受管实现保留该调用的连接直到确认，
两种交错下旧请求均成功，新请求也都跳过已退役层。微基准另行记录稳定服务下的生命周期与分发成本。
[对照实验](../tests/integration/ordered-continuation-evidence.test.mjs) · [基准命令与结果](../benchmarks/README.md#ordered-middleware)

静态分析依据具体语义义务给出 Verified、Refused 或 Unknown。类型化接口和运行时可强制
的权限与清理由构造机制承担。证明、参考语义、受检轨迹和实测的覆盖范围记录在验证入口与保证矩阵中。
[验证入口](../verification/README.md) · [定理与工程对应](guarantees/theorem-mapping.md) · [静态分析边界](reference/cli.md)

原生 Cordis 与受管 Agent Harness 在相同的文件工具、会话 SQLite、工具选择与权限策略下
产生相同的 26 条业务和资源事件及 12 条完成通知。两边均在既有文件调用确认后才完成 Blue 退役。
原生适配器自行追踪已接纳的调用和清理顺序，受管适配器使用作用域和投影。联合回放核对受管调用的实际成员、
权限来源及服务代际，并拒绝插入的 7 条非法记录。这组早期对照使用独立运行时实例。
[运行方式](../examples/agent-harness) · [对照验收](../tests/integration/agent-harness.test.mjs)

发布版 `dsh-free-search@0.9.82` 的 `cache_search` 工具已接入受管协议。两端复用同一工具定义、DSH
执行器与 SQLite 数据，对照模型可见的 schema、真实查询结果、参数错误和语言切换。重启 prompt 提供者后，
原生端失去工具，需要重装插件。受管端停止新准入，同时保留两条已准入调用及其原代际，排空后自动恢复目录与执行。
缓存仍由上游模块持有，这组实验覆盖工具注册、调用与提供者代际。
[锁定依赖及复现命令](../examples/dsh-free-search-cache)

同一 SQLite 负载的计时交替运行原生和受管路径，并输出逐轮样本。两条路径共用 DSH 业务处理，
各自使用不同的登记解析和管线复用方式。结果衡量这项迁移的实际端到端路径。
[计时方法及结果](../examples/dsh-free-search-cache#steady-state-timing-on-the-same-workload)

同一发布版的设置编辑器也已迁移。对照使用真实 DSH 宿主、身份验证和配置编辑器，
检查正常读取、写入、旧修订拒绝及 YAML 持久状态。原生插件在撞名后仍活跃，但占位处理器返回 HTTP 418。
受管入口在两种安装顺序下都返回 409，且不运行竞争处理器。被真实文件锁暂停的写入跨逻辑提供者退役完成，
替换后可读取刚提交的设置。宿主 HTTP 监听器在此期间保持运行。
[设置迁移与复现](../examples/dsh-free-search-settings)

同一真实 profile 中的认证设置写入也已经连接到工具执行。原生 DSH 保留原插件 fiber 和配置引用，
工具目录随 `promptLanguage` 持久写入切到中文。受管路径接收真实设置事件，用原发布包的工具定义构建新版本。
新调用的目录与查询结果对照原生中文路径，持有英文租约的旧调用完成 SQLite 查询后仍读取英文目录，
两次调用共享同一组件代际。
[同一 profile 的组合验收](../examples/dsh-free-search-settings#one-profile-from-settings-edit-to-tool-invocation)

使用 `cordis-lint check --effects --project examples/agent-harness/tsconfig.json --format json`
可复验静态分析覆盖。改为目录与执行共用登记后，重新测得 29 个声明、184 项义务，其中 60 项有证据、124 项为 Unknown，0 项被拒绝。
启动读取站点的声明权限已获得证据。主要缺口包括有序中间件的顺序与回调、子作用域中的异步工作和不透明宿主资源，
严格认证仍拒绝这些 Unknown。

分析器能沿真实 ESM 导入和不可变别名追踪可检查的同步原样转发函数。通过这条路径返回
作用域或服务门面会报告逃逸。可变绑定、CommonJS 转发和不透明函数仍需要其他证据。
[跨模块回归](../packages/eslint-plugin-cordis/test/effects-source.test.mjs)

发布切换的直接和传递依赖回归都在同步取消监听器中尝试进入旧处理器。协调器先标记整个失效闭包，
再发送取消通知。此时新调用返回缺席，旧调用仍使用已固定的代际，切换落定后的新调用使用替代代际。
[运行时对照与回放输入](../verification/conformance/publication-cut-evidence.mjs)

同一已固定的组件代际可以先从旧 SQLite 草稿读摘要，再从新草稿读详情。
`withPublication` 将多个方法绑定到一次选中的实际发布表。新发布和提供者开始退役后，已接纳的旧作用域
仍可调用原表。回放核对同一物理依赖、精确投影、方法序号、子作用域排空和草稿释放次序。
业务方法访问的其他共享数据仍适用各自的契约。
[SQLite 对照与伪造回放](../verification/conformance/publication-lease-evidence.mjs)

Rocq 给出实时启动读取的反例。同一组根组件、同一个已固定的代际、同样的最终贡献状态，
两种合法执行顺序分别发布了数值 0 与 7。反例违反上游 `Covers` 的读写配对前提。
即使读取结果不可修改，实时内容仍受调度影响。封存初始化值和可变贡献袋的乘积模型满足上游
`ConfHyps`，读取与贡献插入可交换，所有操作和逆操作都保持初始化值。
`published` 已接入实际提供者与启动作用域。联合回放验证生效的启动任务、捕获的代际、声明成员权限及读取值，
并证明可接受轨迹保持已封存值。实时业务读取遵循其调用契约。
[反例](../verification/rocq/StartupReadBoundary.v) · [封存观察代数](../verification/rocq/SealedObservation.v)

Agent Harness 在同一个 SQLite 提供者中更新实时策略行后，旧启动仍读取已封存的第一版。
切换到第二版时，过期的索引草稿没有发布，迟到的文件句柄恰好关闭一次。
两套实现都让既有请求按旧策略完成，让新请求使用新策略，并在切换空档拒绝工具调用。
原生适配器显式捕获版本和管理资源排空。此实验把启动输入的稳定性和业务生效时机放在同一个真实负载中检验。
[配对复验](../tests/integration/agent-startup-policy.test.mjs) · [联合回放规则](../verification/rocq/PublishedObservation.v)

单个运行时中的 Alpha 和 Beta 使用各自的工具目录、工作区和 SQLite 会话，11 次模型调用指向同一个物理代际。
混合准入失败时整批保留原状。晚装工具只进入 Alpha，撤回期间旧文件租约持续到请求完成，Beta 的已有代际保持活跃。
受管与原生对照的模型输入、会话记录、通知和资源动作一致。
[Realm 配对实验](../tests/integration/agent-realms.test.mjs)

准入回放增加了物理通道、显式放置和导入权限。上游 `KAbove` 仍需单独建立。实际可运行的两个私有词法分支
在复用同一名称时会触发全局秩环。Rocq 对照按词法提供者拆分名称，保留实际捕获和代际，并恢复该示例的秩。
[Realm 检查器](../verification/rocq/RealmReplay.v) · [秩反例与拆分见证](../verification/rocq/RealmRankBoundary.v)

固定目录下，Rocq 证明已接纳图的秩可提升到按最近私有提供者区分的上下文行。HTTP／SQLite 对照复用同一个
Reader 引用，Alpha 热替换与反向静态装配得到相同的 HTTP 结果和受检端点。联合回放拒绝更远的 Alpha 祖先和
Beta 的同名私有提供者。CLI 的 `inspect --effects --lexical` 可独立检查识别到的源代码上下文。
[一般秩引理](../verification/rocq/LexicalRealmRank.v) · [词法对照](../tests/integration/lexical-assembly.test.mjs)

目录扩展现在有逐步对应定理。只要全部旧声明保持，且旧程序允许创建的子组件也在旧目录中，
固定最终目录中的旧前缀与旧目录的执行状态相同。仅比较已运行的组件会漏掉尚未创建的子组件，
Rocq 给出了会改变捕获的反例。HTTP／SQLite 对照使用真实晚准入，在两个目录下检查旧前缀，
并在最终目录中与反向静态装配比较静止端点。
[目录扩展定理](../verification/rocq/CatalogRunTransport.v) · [配对实验](../tests/integration/catalog-assembly.test.mjs)

可选 Search 出现时，实际轨迹中存在必需依赖已经静止、父子组件仍保留旧捕获的切点。
旧 HTTP 请求继续使用先前捕获的 SQLite 租约。重建后的父子组件通过完整捕获检查，
与反向新装配中的每项当前物理绑定对应。Rocq 分别核验各次装配实际使用的 PID，
再按规范提供者身份比较。证书以同一最终目录中的已接受回放为前提。
[终态定理](../verification/rocq/CatalogOptionalEndpoint.v) · [配对实验](../tests/integration/catalog-assembly.test.mjs)

目录里从未启动的组件也可能有实际结构行为。源码验证现在可从固定的 TypeScript 和运行时包快照取得这些组件的程序，
再用加载后的真实引用与轨迹编号对应。两条真实装配轨迹含有始终未启动的旧根与新根，门禁核对其完整结构词。
加载器在执行前拒绝交换了两条提供指令的产物，Rocq 目录证书也拒绝改写未启动的旧结构词。该验证路径目前覆盖单个显式 Realm 的同步结构子集。
[源码验证入口](../verification/conformance/sealed-source-catalog.mjs) · [回归](../tests/integration/source-catalog-seal.test.mjs)

dsh-ops 报告记录了提示段撞名后反复重启导致的编号漂移。受控原生对照复现了漂移和对旧回调的调用。
修复后的原生对照与受管实现均保持稳定的段名及通知集合。
[报告验收](guarantees/limitations.md#practical-acceptance-from-the-dsh-report) · [提示段回归](../tests/integration/report-prompt-ownership.test.mjs)

受管派生现在读取同一提供者代际中的修订化优先级观测。HTTP／文件对照让输入从 A 变到 B 再回到 A，
在旧草稿返回前发布新版。旧请求持有原文件至结束，迟到的草稿各关闭一次，当前构建失败保留最后一次成功发布，
退役后停止接纳新调用。原生对照手动维护相同的修订检查和资源排空，最终提示内容与全新装配一致。
Rocq 在实际 Calculus 中给出同 PID 的观测变化和修订擦除。每次派生先获取文件，再用该文件构建 SQLite 索引。
旧请求持有整个草稿，其他过期草稿仍可独立关闭索引后释放文件。SQLite 获取失败只释放已获得的文件，
获得两份租约后校验失败则撤回两者。Rocq 把每个草稿的序号投影到各自的 Startup 账本，并核验已声明的获取上限。
[派生的 HTTP 回归](../tests/integration/prompt-publication.test.mjs) · [修订定理](../verification/rocq/ManagedUpdateRevision.v) · [发布回放](../verification/rocq/ManagedUpdateReplay.v)

时序回放使用实际派生 provision、贡献键位置和原子可见性切点，从仍活跃的所有权重建完整观察桶。
相邻键的写入不触发修订，嵌套贡献者在一个切点撤回只产生一次修订。回放在每次草稿开始时用上游优先级解析器
核对缺席、冲突或规范化值。回放按实例插入顺序重建完整失效扫描。两个等优先级的提供者先后变为不可见时，
中途会短暂出现唯一候选。真实运行因此关闭捕获缺席的观察者。门禁拒绝省略这次关闭，也拒绝拆分一次扫描后虚构修订。
Rocq 证明受检扫描会终止于固定点。调度器的进入记录仍依赖宿主，驱动释放与一般响应式进展须独立验证。
[时序观测定理](../verification/rocq/ChronologicalBucketCut.v) · [扫描定理](../verification/rocq/SchedulerSweep.v) · [可选依赖与重入回归](../verification/conformance/scheduler-origin-evidence.mjs)

分组派生在同一可见性切点读取有序输入元组。Agent Harness 原子撤回旧段落和旧披露策略后，独立派生的 HTTP 路由
短暂用旧策略渲染新段落，返回合成的私有路径。分组路由在 SQLite 索引准备期间保留完整旧结果，随后一次发布
已脱敏的新结果。旧请求仍可完成，过期索引独立清理。Rocq 在同一物理状态重算各槽成员和优先级结果，
并拒绝缺少输入、投影不符、槽位互换和跨切点拼接。
[HTTP 对照](../tests/integration/grouped-observation.test.mjs) · [联合回放](../verification/conformance/chronological-managed.mjs)

真实 SQLite 对照区分了当前发布已就绪、旧草稿已排空和所有者已卸载三个边界。过期索引仍在获取时，宿主可以通过
`settle()` 看到新发布，再用 `drainRetired()` 等待旧请求和补偿。这个等待允许当前版本继续服务。
所有者卸载必须排空当前调用和剩余获取。终态检查拒绝尚需启动、重建、撤回或清理的真实轨迹前缀。
有缺失必需依赖或同一视图下已记录失败的实例仍可合法停驻。Rocq 核验逆序清理的递减度量，
任意宿主驱动和业务回调的终止性仍是独立前提。
[SQLite 排空回归](../tests/integration/grouped-settlement.test.mjs) · [终态判据](../verification/rocq/ReactiveFinalQuiet.v) · [清理秩](../verification/rocq/ReactiveRetiredRank.v)

实际联合回放中，每个监视器的构建次数受可见性切点数约束。在已接受的静止终点，切点数又受物理发布和关闭次数约束。
SQLite 对照显示，一次外部重启可由取消回调触发 3 次或 9 次已接纳重启，所有启动和释放均完成。
因此进展证明要计入回调发起的管理请求。包含可选依赖边的环在兼容回放中能反复启动，运行时准入和提取后的秩查询均拒绝该环。
联合回放对每个物理代际核对一次创建、至多一次发布与一次关闭，包含原子关闭中的子代际和未发布的启动。
每个监视器的构建次数因此至多为实际轨迹中 `Begin` 次数的两倍。终态门禁对已声明的物理目录要求严格秩，
即使组件因缺少另一项依赖而始终停驻，也会拒绝含可选边的依赖环。固定目录中的根依赖视图仅受较低秩的
候选提供者影响。该投影保留并列与落选候选，以表达扫描过程中短暂出现的唯一赢家。
联合回放现在保持直接状态的全部转换，最终目录的同一个秩适用于此前各阶段的可达目录。
每次接纳的子组件创建都沿严格增秩的声明边，并消耗父代际在启动时获得的效果额度。
同一实例再次启动必须先完成旧代际的关闭和清理。已记录失败后的重试必须使用新视图或经过显式重启。
旧根因视图过时而关闭时，可以定位实际改变选择结果的低秩候选集，即使两次启动捕获相同。
SQLite 回归覆盖未发布的父代际及尚未启动即被撤回的子实例。完整联合回放中的每次根实例重建现可归因到
同一根的显式重启，或低秩提供者的实际发布、关闭。证明定位到两次启动之间的具体记录与转换状态，
覆盖关闭树中的子代际及前后捕获相同的短暂唯一候选。目录上界按已安装的根计一次首次启动，
每项已接纳重启计一次，物理可见性切点按可能受低秩来源影响的根实例计数。
命名 Realm 中的 SQLite 对照表明，取消通知可让同一个物理子实例在父代际关闭前再次启动。它丢失被撤回的
可选继承绑定，同时保留父代际的私有 Workspace 和祖父代际的私有 Archive。祖父也声明 Workspace，
回放拒绝让它取代更近提供者，也拒绝将父代际误用为 Archive、提前重试或保留已撤回绑定。
普通宿主撤回随父代际重建子实例。

父代际在子实例移除前始终存在，完整祖先链在足够的实际查找深度下保持一致。最近私有声明失活时绑定消失。
相同物理子实例相邻两次启动的捕获必须严格缩小，因此启动次数至多为首次捕获的绑定数加一。
联合回放现在能从已接受的根安装和重启总量与固定目录的秩、效果预算和依赖上限推导启动总量上界。
界覆盖未完成前缀，并同时约束每个派生监视器的尝试次数。驱动、调用终止、调度公平性和
任意 TypeScript 发出踪迹的精化仍需独立证明。
[根实例重建归因](../verification/rocq/JointRootAttempt.v) ·
[子实例回放](../tests/integration/child-capture-causality.test.mjs) ·
[联合计数定理](../verification/rocq/JointRankedGenerationBound.v)

调用确认记录仍先于清理。只有退役代际失去最后一个调用持有时，确认路径才再次推进退役调度。
Realm Agent Harness 基准分别测量无 I/O 调用、实际文件与 SQLite 工作，以及撤回后排空。
[工程基准](../benchmarks/README.md)

Agent Harness 中的目录与执行现在直接观察同一份回调登记。真实文件与 SQLite 对照用同名工具、相同优先级及
不同实现产生竞争。撤回后，新目录和执行只看到剩余工具，旧调用继续持有原文件，关闭一次。
在取消通知重入时，即使组件仍标为活跃，只要其依赖进入退役，目录和分派都会排除该候选。Rocq 证明单令牌
撤销精确移除一项可见元数据，其他键的选择保持。轨迹回放核对所有权和调用收据，元数据编码目前由工程测试检查。
[工程回归](../tests/integration/agent-harness.test.mjs) · [代数证明](../verification/rocq/CatalogedCallback.v)

固定严格秩目录且根安装、重启请求结束后，有物理启动或指定有限观察集合内有派生构建的后续片段构成良基关系。
被批准的启动读取可无限重复且状态不变，证明可从已验收轨迹擦除这些读取。在失效扫描固定点上，
若调用持有已结束且所需宿主回执就绪，非空的退役集合有一个真实检查器可接受的下一步。
这六类退役步骤各自严格降低一个由状态表、启动和撤销记录决定的自然数度量。
仅由这些步骤组成的执行长度受初始度量约束。
[退役度量](../verification/rocq/DirectRetirementPotential.v)

六类退役步骤还保持失效扫描的固定点、无激活和无正在处理的路由准入批次。只要每个仍有退役代际的
可达中间状态至少存在一个宿主就绪的退役前沿，就能构造一条实际检查器接受的有界排空后缀。
[保守退役排空](../verification/rocq/SweptRetirementDrain.v)
其余事件的联合进展、公平性、宿主最终完成和任意 TypeScript 执行的精化仍需分别建立。
[良基性](../verification/rocq/RankedComputationProgress.v) · [退役进展](../verification/rocq/SweptRetirementProgress.v)
· [读取自环](../verification/rocq/ProgressStutter.v)

## 当前组合问题

- **贡献、观察、执行。** 回调与数据成员共用按键存储。每次登记有独立撤销凭据。Rocq 连接精确撤销、
  按令牌擦除的观察与实际上游贡献模型，差分测试比较真实存储的登记顺序和旧撤销凭据。自定义代数仍需可核查契约。
- **权限与解析环境。** 成员级授权在同一个物理代际上分别限制激活和调用，联合回放核对实际拥有者的授权
  与路由凭据。显式共享命名空间继续共享候选。Realm 提供隔离、共享和衰减导入，动态重绑定和拦截仍需保持已固定绑定。
- **时间与一致性。** 统一启动、调用与组件的资源凭据和关闭顺序。发布快照已提供一条稳定输入路径，
  自定义读取契约仍需独立证据。动态装配与响应式派生需要有限外部输入后的收敛条件。
- **工程验收。** 在 Agent Harness 的租户隔离和增量准入对照上继续加入响应式派生。
  比较退役行为、生命周期账本、静态分析覆盖和同负载开销。保留 Notebook 与 HTTP 对照作为独立回归。

## 上游评审

这些独立分支以原始 `alpha-beta-eta/cordis-rocq` 的 `4c4726c` 为基线，经 `Wybxc/cordis-rocq`
提交至原始仓库的 `main` 评审。源码、完整构建命令、假设审计和适用前提见各 PR。

| 上游贡献                                                                  | 已验证的范围                                                                      |
| ------------------------------------------------------------------------- | --------------------------------------------------------------------------------- |
| [冻结贡献代数 #1](https://github.com/alpha-beta-eta/cordis-rocq/pull/1)   | 泛型冻结值与贡献袋，全部操作相遇的 `ConfHyps`，实时读取违反 `Covers` 的可计算反例 |
| [令牌贡献精化 #2](https://github.com/alpha-beta-eta/cordis-rocq/pull/2)   | 成功操作与仍有效的精确撤回擦除到逻辑贡献袋，保留私有标签和重数                    |
| [词法依赖秩 #3](https://github.com/alpha-beta-eta/cordis-rocq/pull/3)     | 上下文重命名保持操作寻址作用域，恢复已有秩和重命名表上的终止定理                  |
| [保守目录扩展 #4](https://github.com/alpha-beta-eta/cordis-rocq/pull/4)   | Core 的闭合旧目录前缀保持，包括分支续体和反应，切换后的后缀可使用新声明           |
| [逻辑观测修订 #5](https://github.com/alpha-beta-eta/cordis-rocq/pull/5)   | 受检切点的修订可擦除，实际贡献与撤销构成同一代际中的 ABA                          |
| [异步资源账本 #6](https://github.com/alpha-beta-eta/cordis-rocq/pull/6)   | 封账后保留迟到预约，已排空轨迹中的成功获取只有一次清理结果                        |
| [可选依赖失败 #7](https://github.com/alpha-beta-eta/cordis-rocq/pull/7)   | 完整 Optional 捕获区分真正失败和过时启动，并核对改变后的重试捕获                  |
| [调用准入与排空 #8](https://github.com/alpha-beta-eta/cordis-rocq/pull/8) | 原子固定依赖、局部继承、撤销后停止新准入及子调用先排空                            |

Scoped 目录传输依赖核心扩展。初步证明覆盖实际 `kstep`、选择与平局，精确续体相等需要显式外延性前提。
词法重命名的完整源执行模拟、调用及启动模型与现有演算的组合、开放世界静态装配和响应式收敛仍分别跟踪。
上游接受相关定义后，按验证锁更新子模块和理论对应，再复验下游精化与工程回归。

## 外部研究线索

- OpenJDK 的结构化并发将子任务终止作为作用域关闭的边界。这里可复用该关闭原则，并把服务代际持有
  和异步资源释放纳入同一个退出条件。[Java Structured Concurrency](https://docs.oracle.com/en/java/javase/26/core/structured-concurrency.html)
- Observed-Remove Set 的唯一标签和置换等价为贡献账本提供了比较对象。可检验按一次登记撤销、
  擦除令牌后的业务观察以及插入次序独立性如何分别建立。[An Optimized Conflict-free Replicated Set](https://arxiv.org/abs/1210.3368)
- 对象能力研究将组件间交互权限绑定到可传递的引用。Cordis 的后续问题是如何在衰减权限时同时保留
  服务身份、阶段和已经固定的代际。[Robust Composition](https://jscholarship.library.jhu.edu/bitstream/handle/1774.2/873/markm-thesis.pdf)

每次新增机制后应复查本记录及链接的保证矩阵，记录足以改变设计的反例、可复现实验和组合证明的前提。
