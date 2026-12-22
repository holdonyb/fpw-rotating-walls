# 三维端点的另一种估计

下列证明给出角核在函数值层面的一致误差。它解释 Lean 文件中多出的正切函数，也说明为何不需要在奇异端点使用广义分部积分。

## 1　把直线和圆周放到同一个变量里

设 $`D>0,\ H\ge1,\ A=1/(4\pi)`$，并以 $`p`$ 表示从常数 1 经有限次降维得到的权。写成

```math
r(t)=\sqrt{D^2+t^2},\quad W(t)=A e^{ir(t)}/r(t),\quad
t=H\sin\theta,\quad V(\theta)=H W(t).
```

去掉共同的球面因子 2，角积分与截断直线积分的差为

```math
\int_0^{\pi/2}(p(\sin^2\theta)-\cos\theta)V(\theta)\,d\theta .
```

权满足 $`p(u)=1+u r_1(u)`$，这是因为降维算子保持常数项 1。于是括号等于 $`q(\theta)\sin^2\theta`$，其中

```math
q(\theta)=r_1(\sin^2\theta)+\frac1{1+\cos\theta}.
```

取 $`M>0`$ 同时控制整个闭区间上的 $`|q|`$ 和 $`|q'|`$。此常数只需依赖权。

## 2　在哪里停止分部积分

取 $`b=(\pi/2)(1-H^{-1/2})`$。由余弦在第一象限的凹性，$`\cos b\ge H^{-1/2}`$。相位函数

```math
E(\theta)=A e^{ir(H\sin\theta)}/i,\qquad
E'(\theta)=H\sin\theta\cos\theta\, V(\theta)
```

使前一段积分等于 $`H^{-1}\int_0^b q\tan\theta\,E'(\theta)\,d\theta`$。上端项不超过 $`M|A|/(H\cos b)`$，下端项消失。由于

```math
|(q\tan\theta)'|\le2M\sec^2\theta,\qquad \int_0^b\sec^2\theta\,d\theta=\tan b,
```

前一段总共至多 $`3M|A|/\sqrt H`$。最后一小段用 $`|\sin\theta|\,|V(\theta)|\le |A|`$ 直接估计，得到 $`\pi M|A|/(2\sqrt H)`$。两个界都与 $`D`$ 无关。

## 3　无穷远端

设 $`F(t)=A e^{ir(t)}/i`$，则 $`F'=tW`$。对 $`T\ge H>0`$ 有

```math
\int_H^T W(t)\,dt =\frac{F(T)}T-\frac{F(H)}H+\int_H^T\frac{F(t)}{t^2}\,dt .
```

右边的模不超过 $`3|A|/H`$。因此只需逐点识别无限直线积分和二维基本解，就得到一致收敛速率。要把这个结论用于外问题，还需证明核的归一化、球面积因子和空间导数估计。只对函数值求出的界不能直接微分。

## 4　直线表示还给出二维衰减

对任意 $`D>0`$，上一节的界使截断积分满足 Cauchy 条件。记其极限为 $`L(D)`$。取 $`H=\sqrt D`$，前段长度为 $`\sqrt D`$，被积函数的模至多 $`|A|/D`$。前后两段相加，得到

```math
\sqrt D\,|L(D)|\le 4|A|,\qquad
G_2(D)=2L(D)\ \Longrightarrow\ \sqrt D\,|G_2(D)|\le 8|A|.
```

[独立检查](../lean/LineTest.lean)证明了极限存在和这个界。等式 $`G_2=2L`$ 若取标准 Hankel 归一化，需另证，[LineProof](../lean/LineProof.lean)用原点行为与出射性完成识别。这里的估计让四维及所有偶维都可以省去额外的二维衰减前提。
