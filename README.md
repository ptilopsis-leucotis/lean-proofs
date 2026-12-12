# lean-proofs

Lean 4 + Mathlib で書いた定理証明の小品集です。

## 内容

* [LeanProofs/TicTacToe.lean](LeanProofs/TicTacToe.lean): **三目並べは引き分け**
  * ビットボードとアルファベータ法によるミニマックス探索を実装し、双方が最善を尽くすと引き分けになることを `decide +kernel` で検証しています。
* [LeanProofs/IrrationalPowRational.lean](LeanProofs/IrrationalPowRational.lean): **無理数の無理数乗が有理数になる例**
  * 無理数 $`a, b`$ で $`a^b \in \mathbb{Q}`$ となるものが存在することを示す古典的な証明です。
  * Mathlib を使った Lean 環境が正しく動作するかを確認するために用意した、短い証明です。
* [LeanProofs/BraidTrefoil.lean](LeanProofs/BraidTrefoil.lean): **3 本の組みひも群と三葉結び目群**
  * 組みひも群 $`B_3 = \langle \sigma_1, \sigma_2 \mid \sigma_1\sigma_2\sigma_1 = \sigma_2\sigma_1\sigma_2 \rangle`$ が三葉結び目群 $`\langle x, y \mid x^2 = y^3 \rangle`$ と同型であることを示します。
  * 置換群 $`S_3`$ への準同型を使って両者が非可換であること（したがって三葉結び目群は自明な結び目の群 $`\mathbb{Z}`$ と同型でないこと）、およびモジュラー群への全射 $`B_3 \to SL(2, \mathbb{Z})`$ を示します。
* [LeanProofs/KraftInequality.lean](LeanProofs/KraftInequality.lean): **Kraft の不等式と情報源符号化定理（下界）**
  * 2 進の語頭符号の符号語長 $`\ell_i`$ について $`\sum_i 2^{-\ell_i} \le 1`$ を示します。
  * その帰結として、確率分布 $`p`$ に対する平均符号長がエントロピー以上であること、$`H(p) \le \sum_i p_i \ell_i`$（ビット単位）を示します。
* [LeanProofs/ChernSimons.lean](LeanProofs/ChernSimons.lean): **Chern–Simons 形式のトランスグレッション公式**
  * 抽象的な超可換微分次数付き代数の上で、行列値 1-形式 $`A`$ と曲率 $`F = dA + A^2`$ について $`d\,\mathrm{tr}\!\left(A\,dA + \tfrac{2}{3}A^3\right) = \mathrm{tr}(F^2)`$ を示します。
  * 系として $`\mathrm{tr}(F^2)`$ が閉形式であること（Chern–Weil）も得ます。
* [LeanProofs/QuadraticGaussSum.lean](LeanProofs/QuadraticGaussSum.lean): **2次 Gauss 和**
  * 任意の自然数 $`N`$ について $`\sum_{r=0}^{N-1} e^{2\pi i r^2/N} = \frac{1+i}{2}\,(1+(-i)^N)\sqrt{N}`$ を示します。

## 動かし方

### 1. Lean をインストール

[elan](https://github.com/leanprover/elan)（Lean のバージョン管理ツール）をインストールします。
Lean 本体は [lean-toolchain](lean-toolchain) で指定されたバージョン（`v4.36.0`）が自動で入ります。

VS Code に拡張機能 [Lean 4](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4) を入れることでも可能です。

### 2. 本リポジトリを取得してビルド

```sh
git clone https://github.com/ptilopsis-leucotis/lean-proofs.git
cd lean-proofs
lake exe cache get  # ビルド済みの Mathlib をダウンロード（数分）
lake build          # 全ファイルを検証
```

`Build completed successfully` と表示されれば、すべての証明が Lean で検証された状態です。

`lake exe cache get` を省くと Mathlib をソースからビルドすることになり、数時間かかります。

### 3. 個別に確認

- VS Code でフォルダを開き、`LeanProofs/` 以下のファイルを開くと、証明の各ステップのゴールが Infoview に表示されます。
- コマンドラインで 1 ファイルだけ検証する場合は以下です:

  ```sh
  lake env lean LeanProofs/IrrationalPowRational.lean
  ```

## ライセンス

[Apache License 2.0](LICENSE) で公開しています。
