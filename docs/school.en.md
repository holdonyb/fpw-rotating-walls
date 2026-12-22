# Can two different objects give every microphone the same echo?

## 1. Pin a string at its second node

Imagine a string with displacement $`y(x,t)=\sin x\cos t`$. Mark $`x=\pi`$. Half a second later the string has moved but the mark has not. The reason is simple. Whatever the time, its multiplier $`\sin\pi`$ stays zero. The same happens at $`x=2\pi`$.

Watch only the string to the right of $`2\pi`$. Suppose the string was fixed at the first mark. Cut it back and fasten it at the second mark. The old motion on the right still satisfies the new condition. This explains how an existing node could hide a change. We still need to make two nodes using a wave arriving from far away.

## 2. What does silence mean?

Pressure can be written as $`a\cos t+b\sin t`$. At time zero a zero reading gives only $`a=0`$. A quarter period later the reading is $`b`$. With $`a=0,b=3`$, the first measurement is silent and the second is as loud as possible. Pack the readings into $`a+ib`$. A sound-soft wall requires that complex number to vanish everywhere on it.

Add one more pair of readings. At one point the incoming wave contributes $`1+0i`$ and the echo contributes $`-1+0i`$. Their sum vanishes. Change the echo to $`-1+0.01i`$. The first reading remains perfect and the second exposes the error. Both conditions in the paper must hold exactly.

## 3. Turning a curve into a wall

![Meridian and ring](figures/rotation.png)

The two central outlines on the left are alternate boundaries. The four small circles stand for passive scatterers shared by both alternatives. The existence argument chooses their actual number. On the right a circle has revolved about a distant line. Fill its interior too and you obtain a solid torus. Each small disk similarly produces a ring of small cross section.

Try a size calculation. With the center ten meters from the axis and a circle radius of two meters, the nearest and farthest distances are eight and twelve meters. The hole survives. Increase the radius to three and the nearest distance becomes seven. The second solid torus strictly contains the first, leaving the axis free. These numbers describe geometry only.

## 4. Why copying the picture fails

Wrap two equally wide strips of paper around circles of radii eight and twelve. The second uses fifty percent more paper. Equal lengths in the drawing sweep out different areas through which the wave travels. An extra term in the wave equation accounts for this. Simply copying the planar pressure generally violates the equation.

Move the center from ten to a thousand, keeping the cross-sectional radius two. The ratio of outer to inner circumferences drops from $`12/8=1.5`$ to $`1002/998\approx1.004`$. The change is small and still present. The second half of the proof deals with that remaining discrepancy.

## 5. How can shrinking errors give an exact zero?

Suppose a device has error $`3x-1`$. Start at zero and turn its dial by $`(1-3x)/4`$ each time. The first positions are $`1/4`$, $`5/16`$, and $`21/64`$. Substitute the update into the error formula. Each error is a quarter of the previous one. The turns sum to a convergent geometric series. The limiting position $`1/3`$ makes the error exactly zero.

The paper fixes a sufficiently large finite rotation radius and then adjusts an entire curve. A curve has infinitely many possible ripples. The proof must control them simultaneously. It must also remove one remaining number by conservation of acoustic current. Only then can we exchange boundaries as in the string example.

**Check yourself.** Does equal loudness in every direction imply equal echoes? No. The numbers $`1`$ and $`i`$ both have magnitude one but differ by a quarter period. The construction matches amplitude and phase. It uses shared scatterers and leaves the single ball-like obstacle question open.
