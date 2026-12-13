# Eine dreidimensionale Klasse mit großen Anfangsdaten

AI-assisted research note by @Alexispap, 13 December 2026. **A sufficient condition for unmodified data.** For vertical period $1/N$, the horizontal velocity gradient is controlled relative to $N$. The full initial velocity can be arbitrarily large in $L^3$. The theorem below does not treat arbitrary data. The [Lean file](Horizontal.lean) checks only the scalar improvement and continuation from the stated estimates.

Wir betrachten die ungetriebenen Navier-Stokes-Gleichungen auf dem Einheitstorus mit Viskosität eins. Die dritte Koordinate heißt $z$, die ersten beiden zusammen heißen $x$. Für $u=(a,b)$ bezeichnet $a$ die beiden horizontalen Komponenten und $b$ die vertikale. Ein Balken bezeichnet das Mittel über $0\le z\le1$.

**Satz.** Das Anfangsfeld sei glatt, divergenzfrei und habe in $z$ die Periode $1/N$ für eine natürliche Zahl $N\ge1$. Setze $\delta=1/256$. Es genügen

$$
 \|\nabla a_0\|_2\le\delta N,\qquad
 \bar b_0=c+\phi_0+\psi_0,\qquad
 \|\phi_0\|_\infty\le\delta N,\qquad \|\psi_0\|_4\le\delta\sqrt N ,
$$

wobei $c$ konstant und $\phi_0,\psi_0$ glatt auf dem zweidimensionalen Torus sind. Dann ist die Lösung global glatt. Insbesondere gibt es keine zusätzliche Schranke an die horizontalen Ableitungen von $b_0$ oder an die Größe des gesamten Anfangsfeldes in $L^3$. Die Anfangsdaten werden in diesem Satz nicht verändert.

**Beispiel mit beliebig großem $L^3$-Wert.** Bereits für $N=1$ wähle eine glatte, nichttriviale Funktion $f$ mit kompaktem Träger in der offenen Einheitskreisscheibe. Im Innern eines Periodenquadrats setze $f_m(x)=f(m(x-x_*))$ mit Mittelpunkt $x_*$ und $m\ge3$ und setze sie periodisch fort. Dann sind

$$
 a_0=\eta (f_m,0)\sin(2\pi z),\qquad
 b_0=\frac{\eta}{2\pi}\partial_1 f_m\cos(2\pi z)
$$

divergenzfrei. Da $\|\nabla_x f_m\|_2=\|\nabla f\|_2$ und $\|f_m\|_2=m^{-1}\|f\|_2$, genügt ein einziges hinreichend kleines festes $\eta>0$ für alle $m$. Dagegen wächst $\|b_0\|_3$ proportional zu $m^{1/3}$. Die Felder hängen von allen drei Koordinaten ab. Der horizontale Transportterm $(u_0\cdot\nabla)a_{0,1}=\eta^2 f_m\partial_1 f_m$ ist für geeignetes $f$ kein Teil einer reinen Druckkraft, weil seine Ableitung nach $x_2$ nicht verschwindet und die zweite Komponente null ist.

Für große $N$ darf man außerdem eine horizontale Strömung der Form $(\eta N\sin(2\pi x_2),0)$ und ein beliebiges glattes vertikales Mittel vom Betrag höchstens $\delta N$ zulassen. Dafür ersetzt man alle drei Vorkommen von $2\pi$ in der Formel für $a_0,b_0$ durch $2\pi N$ und wählt $\eta$ gegebenenfalls kleiner, unabhängig von $N,m$.

## 1. Hilfsabschätzungen

Die vertikale Periode bleibt durch eindeutige lokale glatte Lösbarkeit erhalten. Durch einen Wechsel in ein vertikal bewegtes Bezugssystem dürfen wir $c=0$ annehmen. Auf der glatten Existenzzeit setzen wir

$$
 H=\bar a,\quad v=a-H,\quad \theta=\bar b,\quad w=b-\theta,
 \qquad E=\|\nabla a\|_2^2,\quad D=\|\Delta a\|_2^2=\|\nabla^2 a\|_2^2 .
$$

Die letzte Gleichheit folgt durch partielle Integration. Es gilt $E\le D/(4\pi^2)$. Für Felder $F$ schreiben wir $|F|_{2,z}(x)=(\int_0^1 |F(x,z)|^2\,dz)^{1/2}$ und entsprechend $|F|_{\infty,z}$. Ist $\bar F=0$, so gilt punktweise in $x$

$$
 |F|_{\infty,z}\le N^{-1}|\partial_z F|_{2,z}.
$$

Zum Beweis subtrahiert man den Mittelwert auf einer Periode und schätzt jede Differenz durch das Integral der Ableitung auf dieser Periode ab. Cauchy-Schwarz und Periodizität liefern die Behauptung.

Setze $A=|\nabla a|_{2,z}$ und $B=|\nabla^2 a|_{2,z}$. Für eine Funktion $g$ des horizontalen Ortes gilt

$$
 \|g\|_4^2\le\|g\|_2(\|g\|_2+\sqrt 2\|\nabla_x g\|_2).
$$

Dazu schätzt man $g^2$ in jeder Koordinatenrichtung durch das jeweilige eindimensionale Mittel von $g^2$ plus das Integral von $2|g||\partial_i g|$ ab. Man multipliziert die beiden Abschätzungen und integriert. Die Faktoren hängen von getrennten Variablen ab. Das arithmetisch-geometrische Mittel und Cauchy-Schwarz geben die Formel. Wegen $|\nabla_x A|\le B$ folgt

$$
 \|A\|_4^2\le 2\sqrt{ED},\qquad
 \big\||\nabla v|_{2,z}\big\|_4^2\le 2D/N .
 \tag{1}
$$

Für die zweite Ungleichung verwendet man $\|\nabla v\|_2\le\sqrt D/N$ und zusätzlich $\|\nabla v\|_2\le \sqrt D/(2\pi)$. An Nullstellen der Norm kann man zunächst die Quadratwurzel nach Addition einer positiven Konstanten unter der Wurzel verwenden und diese dann gegen null schicken.

Eine weitere benötigte Schranke ist

$$
 \big\||v|_{2,z}\big\|_\infty\le 7\|v\|_2^{1/2}D^{1/4}
 \le 7N^{-1/2}(ED)^{1/4}.
 \tag{2}
$$

Für $v\ne0$ zerlegen wir die horizontale Fourierreihe bei $R=D^{1/4}/\|v\|_2^{1/2}\ge1$. Die Summe der $L^2_z$-Normen der Koeffizienten mit $|k|\le R$ ist höchstens $3R\|v\|_2$. Für die restlichen Terme gilt nach Cauchy-Schwarz die Schranke $\sqrt{12}\sqrt D/R$. Tatsächlich ist $\sum_{|k|>R}|k|^{-4}\le 48/R^2$, da die Schale $2^j R<|k|\le 2^{j+1}R$ höchstens $36\cdot4^jR^2$ Punkte hat. Der Faktor $(2\pi)^{-2}$ der zweiten Ableitungen macht die angegebene Schranke sogar kleiner. Für $v=0$ gilt (2) direkt.

## 2. Die Gleichung für das vertikale Mittel

Aus $\partial_z w=-\operatorname{div}_x a$ folgt $|w|_{\infty,z}\le\sqrt2 A/N$. Der gemittelte vertikale Impulssatz lautet

$$
 \partial_t\theta+H\cdot\nabla_x\theta-\Delta_x\theta
 =-\operatorname{div}_x G,\qquad G=\overline{v w}.
$$

Hierbei ist $\operatorname{div}_x H=0$. Wir zerlegen $\theta=\phi+\psi$. Beide Teile werden von $H$ transportiert und diffundieren, nur $\psi$ erhält die rechte Seite. Die Anfangswerte sind $\phi_0,\psi_0$. Das Maximumprinzip sichert $\|\phi(t)\|_\infty\le\|\phi_0\|_\infty$. Mit (1) und (2) gilt

$$
 \|G\|_4\le 14 N^{-3/2}\sqrt{ED}.
$$

Testen der Gleichung für $\psi$ mit $\psi^3$ und die Ungleichung $2rs\le r^2+s^2$ liefern

$$
 \tfrac14(\|\psi\|_4^4)' +\tfrac32\int \psi^2|\nabla_x\psi|^2
 \le\tfrac32\|\psi\|_4^2\|G\|_4^2.
$$

Mit $X=\|\psi\|_4^2$ folgt somit

$$
 X(t)\le X(0)+588 N^{-3}\int_0^t E(s)D(s)\,ds .
 \tag{3}
$$

Für die Division an Nullstellen verwendet man zuerst $(X^2+\varepsilon)^{1/2}$ und lässt dann $\varepsilon$ gegen null gehen.

## 3. Der Druck und die horizontalen Ableitungen

Schreibe $Q_{ij}=\partial_{x_j}a_i$, $q=\partial_z a$ und $d=\operatorname{tr}Q=-\partial_z b$. Der Druck erfüllt

$$
 -\Delta p=\operatorname{tr}(Q^2)+2q\cdot\nabla_x b+d^2 .
$$

Testen der horizontalen Gleichung mit $-\Delta a$ liefert

$$
 \tfrac12 E'+D =
 \int d(2d^2-|Q|^2-\det Q)
 +\int(d|q|^2-q\cdot Qq)
 +\int \nabla_x b\cdot C,\qquad C=(2dI-Q^\top)q .
 \tag{4}
$$

Zur Kontrolle der Rechnung liefert der Druck $-\int d\Delta p$. Der Transportterm ist das Negative des Integrals von

$$
 \operatorname{tr}(Q^2 Q^\top)+q\cdot Qq+q\cdot Q\nabla_x b-d|q|^2.
$$

Die Identität $Q^2=d Q-(\det Q)I$ für zweidimensionale Matrizen gibt (4).

Die ersten beiden Integrale rechts in (4) sind zusammen im Betrag höchstens

$$
 \int (6|d|+2|q|)|\nabla a|^2
 \le (6\sqrt2+2)N^{-1}\int B A^2
 \le 22 N^{-1}\sqrt E D .
$$

Hier haben $d$ und $q$ beide vertikales Mittel null. Für den letzten Term in (4) integrieren wir die horizontale Ableitung auf $C$. Die Produktregel liefert

$$
 |\operatorname{div}_x C|\le 12 |\nabla a||\nabla^2 a|.
$$

Denn die Ableitungen von $2dI-Q^\top$ ergeben den Vektor $2\nabla_x d-\Delta_x a$ von Länge höchstens $3\sqrt 2|\nabla^2 a|$, und $|2dI-Q^\top|\le5|\nabla a|$. Der Anteil mit $w$ ist somit im Betrag höchstens $12\sqrt2 N^{-1}\int A^2 B\le 34 N^{-1}\sqrt E D$.

Für den Anteil mit $\theta$ darf man in $C$ zuerst $a$ durch $v$ ersetzen. Der Unterschied $-(\nabla_x H)^\top q$ hat vertikales Mittel null. Für den Anteil mit $\phi$ erhält man also die Schranke $12\|\phi_0\|_\infty D/N$, für den mit $\psi$ nach Hölder und (1) die Schranke $18\|\psi\|_4D/\sqrt N$. Insgesamt gilt

$$
 \tfrac12 E'+D\le
 \left(60\,\frac{\sqrt E}N+12\,\frac{\|\phi_0\|_\infty}N+
 18\,\frac{\|\psi\|_4}{\sqrt N}\right)D.
 \tag{5}
$$

## 4. Abschluss und Reichweite

Solange die Klammer in (5) höchstens $1/2$ ist, gilt $E(t)+\int_0^t D\le E(0)$. Nach (3) folgt dann

$$
 X(t)\le\delta^2 N+588\delta^4 N<4\delta^2 N .
$$

Deshalb ist die Klammer höchstens $108\delta<1/2$. Bei Zeit null gilt dies ebenfalls. Durch Stetigkeit bleibt die Schranke bis zum Ende der glatten Existenzzeit gültig.

Für die volle Größe $Y=\|\nabla u\|_2^2$ und $Z=\|\Delta u\|_2^2$ gilt

$$
 \tfrac12Y'+Z\le C\int |\nabla a||\nabla u|^2
 \le C\sqrt E\,Y^{1/4}Z^{3/4}
 \le \tfrac12 Z+C' E^2Y .
$$

Tatsächlich enthält jedes Produkt $\partial_k u_j\partial_j u_i\partial_k u_i$ eine Ableitung von $a$ oder den Faktor $\partial_z b=-d$. Die mittlere Schranke folgt durch Interpolation zwischen $L^2$ und $L^6$ und die Sobolev-Ungleichung für die mittelwertfreien Ableitungen. Damit bleibt $Y$ auf jedem endlichen Zeitintervall beschränkt. Die [Fortsetzung bei beschränkter $H^1$-Norm](Bounds.md#3-product-threshold-and-blow-up-rate) beweist die Behauptung.

Der Beweis benötigt die kleine Klammer in (5). Bei allgemeinen Daten ist die vertikale Periode vorgegeben. Man kann $N$ also nicht nachträglich beliebig vergrößern. Damit bleibt die Frage der Regularität für beliebige Anfangsfelder offen.
