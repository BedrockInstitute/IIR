# 一般索引归纳递归的证明论强度：按宇宙层级的精确分类

[![typecheck](https://github.com/BedrockInstitute/IIR/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/BedrockInstitute/IIR/actions/workflows/verify.yml?query=branch%3Amain)

[English](README.md) · [中文](README.zh.md) · [日本語](README.ja.md)

带可数多个宇宙的一般索引归纳递归理论（General IIR）与加入递归 Mahlo 集有限链存在公理的 Kripke–Platek 集合论具有相同的证明论序数．集合论一侧以带无穷公理的 KP 为基础，对每个从外部指定的有限长度，各加一条公理，断言存在一条由递归 Mahlo 集依次以成员关系相连而成的链．我们在同一份推导上施加两个限制，据此对有限片段作出精确分类，并逐个二元原始递归程序比较两边可证的良基性．即使程序的零关系不是良序，比较仍然成立．

| 语言 | 论文 | 技术补充 |
| --- | --- | --- |
| English | [PDF](paper/pdf/iir.en.pdf) · [TeX](paper/iir.en.tex) | [PDF](paper/pdf/supplement.en.pdf) · [TeX](paper/supplement.en.tex) |
| 中文 | [PDF](paper/pdf/iir.zh.pdf) · [TeX](paper/iir.zh.tex) | [PDF](paper/pdf/supplement.zh.pdf) · [TeX](paper/supplement.zh.tex) |

四份 PDF 中的 Lean 链接均指向[证明版本 `c1c04203b6fd`](https://github.com/BedrockInstitute/IIR/tree/c1c04203b6fdb1c0660a764b961506e78523cff7)．另见[定理定位表](tools/locations.tsv)和[公理依赖表](tools/expected.tsv)．

## 精确分类

给定一份有限推导．高度至多为 $h$，是指每次使用宇宙引入规则或宇宙代入规则时，下标都严格小于 $h$．若一次数据运算允许用第 $d$ 层的类型为递归实参族编索引，数据本身也在第 $d$ 层，而输出类型所在的宇宙更高，就称这一层在该次使用中**有效**．所有前提和等式的推导都计入，同一层只计一次．用 $b$ 限制有效层的总数．

以 *A*、*I*、*M* 依次表示可容许域、递归不可达域和递归 Mahlo 域．每个域都是传递集．从左到右，相邻两域中前者是后者的元素．对每个从外部给定的有限数 *n*，在 KP 上添加一条公理，断言相应的链存在．

| 上限 *b* | *h* = 2 | *h* = 3 | *h* = 4 |
|:---------:|:-------:|:-------:|:-------:|
| 0 | Aⁿ | I²Aⁿ | I³Aⁿ |
| 1 | MAⁿ | MIAⁿ | MI²Aⁿ |
| 2 | MAⁿ | M²Aⁿ | M²IAⁿ |
| 不限 | MAⁿ | M²Aⁿ | M³Aⁿ |

例如，高度至多为 4、有效层至多有两层时，**M²IAⁿ** 表示两个递归 Mahlo 域，接一个递归不可达域，再接 *n* 个可容许域．

一般地，当 $h \geq 2$ 时，令 $a = \min(b,h-1)$．除 $(h,b)=(2,0)$ 外，链的形式为

$$
M^a I^{h-1-a} A^n.
$$

在 $(2,0)$ 处，链只有 **Aⁿ**．只要 $b \geq h-1$ 就适用最后一行．高度低于 2 时，没有程序能通过闭项检验．[检验的精确定义](paper/calculus.zh.tex)还要求推导出闭项所居类型的形成判断．

高度至少为 2 时，证明论序数按 $(a,h)$ 的字典序严格递增．撤去两个限制后，参照理论在 KP 上对每个从**外部**给定的有限数 $m$ 断言存在由 $m$ 个递归 Mahlo 域组成的链．这里没有一条公理要求存在一个以模型中全部自然数为指标的统一序列．

## 阅读指引

- [有限宇宙层级](IIR/Spectrum/Calibration.lean)给出逐程序的双参数比较和证明论序数等式．[严格比较](IIR/Spectrum/UnrestrictedHeight.lean)确定各项检验之间的蕴涵关系．
- [完整的 General IIR](IIR/Results/Theorems.lean)证明 `GeneralIIR.sameCode`、`exactOrdinal`、`finiteSupremum` 和 `equiconsistency`．给定程序 $q$，两边分别检验可及性的闭项和沿同一关系 $q(y,x)=0$ 的归纳原理．比较序数时，只对实际的严格良序取上确界．
- [集合论参照](IIR/External.lean)与[有限检验](IIR/Calibration/FixedTables.lean)在不借助类型论的情况下定义各类域．[技术补充](paper/tests.zh.tex)解释这些检验何以充分．
- [机检范围](paper/verification.zh.tex)区分对象演算中的推导、Lean 中使用的经典推理，以及不同表述之间的数学比较．[直接下界](paper/direct.zh.tex)不使用 `Classical.choice`．有限层级分类使用了完备性定理．

[类型论规格](paper/calculus.zh.tex)遵循 [Kovács 的论文](https://doi.org/10.1145/3776685)．[规则对照](paper/concordance.zh.tex)说明如何处理显式代入、判断相等、普通原语和带索引的原语．这里的结论限于所列演算．Dybjer 与 Setzer 在 2006 年提出的逻辑框架的模型高度问题、整个 Agda 的强度分类及在原始递归算术内的归约，均在本工作范围之外．

## Palomar 中的定理陈述

[陈述文件](Challenge.lean)只导入 `Std`．[解答文件](Solution.lean)导入形式化证明库．两边使用同一程序，第一个输入都是前驱．[配置文件](comparator.json)选取 `LevelTests` 中的五条定理，证明均未向项目添加公理．

- `classification` — 存在同时满足两个界的闭项推导，当且仅当相应集合论的每个外延模型都满足该归纳原理．高度低于 2 时，两项检验都不通过．
- `unbounded` — 存在不受这两个界限制的闭项推导，当且仅当该归纳原理在相应集合论的每个外延模型中成立．这里的集合论是 KP 加上每个外给有限长度的递归 Mahlo 链的存在公理．
- `inclusion` — 高度至少为 2 时，各片段所接受的程序集按字典序包含，先比较截断后的有效层数上限，再比较高度．
- `shape` — 对任一获接受的程序，令 $b$ 为最小的有效层数上限，$s$ 为在此上限下的最小高度．按（层数，高度）排列，允许的参数对恰为位于 $(b,s)$ 或 $(b+1,b+2)$ 之上的各对．
- `separation` — 在模型检验中，每一对可能的最小值都可由标准自然数上的原始递归严格良序实现．陈述不涉及下列两项语法赋值，证明使用了指定演算的分类定理．

这里“之上”按坐标分别比较，允许相等．集合论检验也量化到非标准模型，所用的自然数域的子集须由模型内的集合表示．程序和有限链长的量词均在外部．可靠性与完备性定理把模型检验同相应句子的可证性联系起来．[序数等式](IIR/Results/Theorems.lean)把两边共同的可证性谓词限制到实际的严格良序上．五条定理给出程序比较并说明界限最优，序数与一致性等结论另有各自的 Lean 陈述．

同一配置中的两项定义指定演算和检验目标．[Solution.lean 中的赋值](Solution.lean#L101)是核对数学陈述的一部分．

- `LevelTests.tables` 给出带标注语法中各原语的类型和等式，取值为 `GeneralIIR.Builder.finished.display`．
- `LevelTests.target` 取值为 `Annotated.AccAll`，即断言每个输入都可及的闭类型．

仅凭两个字段的类型无法唯一确定这些取值．陈述固定了推导规则、两种计数、模型检验与分离实例．例如，$(0,4)$ 要求在高度 4 不用有效层时通过，在高度 2 使用一个有效层时也通过，而在高度 3 不用有效层时不通过．[定义核验](tools/Statements.lean)还检查两条定义等式、表的匹配和合法性、每个目标类型的形成，以及与库中有限片段检验的一致性．[正文](paper/verification.zh.tex)说明还需怎样对照数学表述．

`Challenge.lean` 中的七个待填项是有意保留的．默认构建检查证明库和 `Solution`，两者均不导入 `Challenge`．`permitted_axioms` 中的三项规定许可上限．实际依赖方面，五条定理都使用全部三个标准公理，两项定义只使用 `propext` 和 `Quot.sound`．下述逐项检查由 Lean 读出实际依赖．[项目元数据](formalization.yaml)记录成果范围、先前工作、贡献分工及 AI 的使用情况．

## 复现

使用 `lean-toolchain` 指定的 Lean 版本和 Python 3.10 或更高版本．证明库只依赖 Lean 发行版自带的库．在全新检出的仓库中运行

```sh
lake build
lake env lean -DwarningAsError=true tools/Declarations.lean
python3 tools/paper.py
python3 tools/registry.py
```

在本地打开 `online/index.html`．各模块页面列出项目的全部声明．若 Lean 记录了源码范围，页面还提供行号链接．审计从项目的每个安全声明出发，沿类型和值追踪依赖，拒绝项目自设的公理、依赖图中的不安全代码或部分函数，以及 `propext`、`Quot.sound`、`Classical.choice` 以外的公理．编译器还会为某些递归定义和构造子编号生成可执行版本．审计核实其来源后将它们排除在证明依赖图之外．

对[选定的声明](tools/roots.txt)，另有一项检查将传递公理依赖及所引声明的源码位置同审核过的表逐项比较．重新生成 HTML、证明索引与源码链接无须访问网络服务．

单独运行 `python3 tools/replay.py`，可导出选定的声明及其证明依赖，再用指定工具链自带的六个检查器重放．如需保留导出结果供独立审查，可运行 `python3 tools/replay.py --output .lake/review`，输出目录须为新目录．常规验证与导出重放都以本地构建环境可信为前提．导出只为其中包含的声明提供证据，核对论文还须检查定义．

CI 另运行 `python3 tools/registry.py --exports .lake/comparison`．这一步单独编译陈述文件，并用 Lean 的 `Lake.Check` 在新导出上核对陈述与公理．陈述文件中七个待填项引起的警告符合预期．两份导出应写入新目录．

在支持 bubblewrap 且用户命名空间可用的 Linux 上，运行 `python3 tools/registry.py --compare`，可在沙箱中用 Comparator 调用 NanoDa、con-ron 及 Lean．检查器配置只在运行时生成，提交文件不含检查器命令．本地检查的范围与限制见[核验说明](VERIFICATION.md)．

如需生成两种语言的论文和技术补充 PDF，在 Lean 审计后运行 `python3 tools/paper.py --pdf xelatex`．需要 XeLaTeX、中文语言包、Fandol、fontspec、amsmath、amsthm、geometry、enumitem、fancyvrb、xcolor 和 hyperref．若离线 Tectonic 缓存包含同样的文件，也可用 `--pdf tectonic`．本地生成的 PDF 链接到本地 HTML，分享时请保留 `paper/` 与 `online/` 的相对路径．若要链接已公开的版本，在排版前将 `\newcommand{\gitref}{COMMIT_SHA}` 写入本地的 `paper/gitref.tex`，其中使用已核实的完整提交散列．

## 署名与许可

Peter Zhang 提出问题并主持研究．Codex 智能体完成证明开发、Lean 编程、文稿起草及分工复核．这里不声称已有独立的人类同行评审报告．仓库采用 [Apache License 2.0](LICENSE)．在 [Hexagon](https://hexagonmath.org/2612.13271) 和 [aiXiv](https://aixiv.online/abs/2612.13782) 上发表的论文均采用 [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/) 许可协议．
