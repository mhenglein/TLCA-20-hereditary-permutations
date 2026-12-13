import HP.Steps

namespace HP
open Tm

/-! A binary-tree Church encoding of de Bruijn syntax. -/

inductive BTree where
  | leaf
  | node (left right : BTree)
  deriving DecidableEq, Repr

def leaf : Tm := lam (lam (var 1))

def nodeBody : Tm :=
  lam (lam (lam
    (app (app (var 0) (app (app (var 3) (var 1)) (var 0)))
      (app (app (var 2) (var 1)) (var 0)))))

def node : Tm := lam nodeBody

def treeCode : BTree → Tm
  | .leaf => leaf
  | .node l r => app (app node (treeCode l)) (treeCode r)

def natTree : Nat → BTree
  | 0 => .leaf
  | n+1 => .node .leaf (natTree n)

def tagVar : BTree := .leaf
def tagApp : BTree := .node .leaf .leaf
def tagLam : BTree := .node (.node .leaf .leaf) .leaf

def enc : Tm → BTree
  | .var i => .node tagVar (natTree i)
  | .app m n => .node tagApp (.node (enc m) (enc n))
  | .lam b => .node tagLam (enc b)

def code (t : Tm) : Tm := treeCode (enc t)

theorem natTree_inj : Function.Injective natTree := by
  intro i j h
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => simp [natTree] at h
  | succ i ih =>
    cases j with
    | zero => simp [natTree] at h
    | succ j =>
      injection h with _ h'
      exact congrArg Nat.succ (ih (by simpa [natTree] using h'))

theorem enc_inj : Function.Injective enc := by
  intro t u h
  cases t with
  | var i =>
    cases u with
    | var j =>
      injection h with _ hp
      exact congrArg Tm.var (natTree_inj hp)
    | app m n => simp [enc, tagVar, tagApp] at h
    | lam b => simp [enc, tagVar, tagLam] at h
  | app m n =>
    cases u with
    | var i => simp [enc, tagVar, tagApp] at h
    | app m' n' =>
      injection h with _ hp
      injection hp with hm hn
      exact Eq.trans
        (congrArg (fun z => app z n) (enc_inj hm))
        (congrArg (fun z => app m' z) (enc_inj hn))
    | lam b => simp [enc, tagApp, tagLam] at h
  | lam b =>
    cases u with
    | var i => simp [enc, tagVar, tagLam] at h
    | app m n => simp [enc, tagApp, tagLam] at h
    | lam b' =>
      injection h with _ hb
      exact congrArg Tm.lam (enc_inj hb)

theorem treeCode_inj : Function.Injective treeCode := by
  intro t u h
  induction t generalizing u with
  | leaf =>
    cases u with
    | leaf => rfl
    | node l r => simp [treeCode, leaf, node] at h
  | node l r ihl ihr =>
    cases u with
    | leaf => simp [treeCode, leaf, node] at h
    | node l' r' =>
      injection h with h₁ h₂
      injection h₁ with _ h₃
      exact Eq.trans
        (congrArg (fun z => BTree.node z r) (ihl h₃))
        (congrArg (fun z => BTree.node l' z) (ihr h₂))

theorem code_inj (h : code t = code u) : t = u := by
  apply enc_inj
  apply treeCode_inj
  exact h

theorem leaf_closed : Closed leaf := by
  simp [Closed, Scoped, leaf]

theorem node_closed : Closed node := by
  simp [Closed, Scoped, node, nodeBody]

theorem treeCode_closed : ∀ T, Closed (treeCode T)
  | .leaf => leaf_closed
  | .node l r => (node_closed.app (treeCode_closed l)).app (treeCode_closed r)

theorem enc_code_closed : ∀ t, Closed (code t)
  | .var _ => treeCode_closed _
  | .app _ _ => treeCode_closed _
  | .lam _ => treeCode_closed _

theorem code_closed (t : Tm) : Closed (code t) := enc_code_closed t

def mkApp : Tm :=
  lam (lam
    (app (app node (app (app node leaf) leaf))
      (app (app node (var 1)) (var 0))))

def fold : Tm :=
  lam (lam
    (app (app mkApp (app (app mkApp (code node)) (var 1))) (var 0)))

def diag : Tm :=
  lam (app (app mkApp (var 0)) (app (app (var 0) (code leaf)) fold))

theorem code_app_shape (m n : Tm) :
    code (app m n) =
      app (app node (app (app node leaf) leaf))
        (app (app node (code m)) (code n)) := rfl

theorem inst_lam_body (A c : Tm) (hA : Closed A) (hc : Closed c) :
    inst (lam (app A (app (app node (var 1)) (var 0)))) c =
      lam (app A (app (app node c) (var 0))) := by
  simp [inst, sub, up, push, hA.sub_eq, hc.ren_eq, node_closed.sub_eq]

theorem inst_app_body (A B c : Tm) (hA : Closed A) (hB : Closed B) :
    inst (app A (app (app node B) (var 0))) c =
      app A (app (app node B) c) := by
  simp [inst, sub, hA.sub_eq, hB.sub_eq, node_closed.sub_eq]

theorem mkApp_code (m n : Tm) :
    Steps (app (app mkApp (code m)) (code n)) (code (app m n)) := by
  unfold mkApp
  apply Steps.trans (Steps.left Steps.beta)
  have hA : Closed (app node (app (app node leaf) leaf)) :=
    node_closed.app ((node_closed.app leaf_closed).app leaf_closed)
  rw [inst_lam_body _ _ hA (code_closed m)]
  apply Steps.trans Steps.beta
  rw [inst_app_body _ _ _ hA (code_closed m)]
  exact Steps.refl

def node1 (a : Tm) : Tm :=
  lam (lam (lam
    (app (app (var 0) (app (app a (var 1)) (var 0)))
      (app (app (var 2) (var 1)) (var 0)))))

def node1Body (a : Tm) : Tm :=
  lam (lam
    (app (app (var 0) (app (app a (var 1)) (var 0)))
      (app (app (var 2) (var 1)) (var 0))))

def node2 (a b : Tm) : Tm :=
  lam (lam
    (app (app (var 0) (app (app a (var 1)) (var 0)))
      (app (app b (var 1)) (var 0))))

def node2Body (a b : Tm) : Tm :=
  lam
    (app (app (var 0) (app (app a (var 1)) (var 0)))
      (app (app b (var 1)) (var 0)))

def node3 (a b c : Tm) : Tm :=
  lam
    (app (app (var 0) (app (app a c) (var 0)))
      (app (app b c) (var 0)))

def node3Body (a b c : Tm) : Tm :=
  app (app (var 0) (app (app a c) (var 0)))
    (app (app b c) (var 0))

theorem node_inst1 (a : Tm) (ha : Closed a) :
    inst nodeBody a = node1 a := by
  simp [nodeBody, node1, inst, sub, up, push, ren, ha.ren_eq]

theorem node_inst2 (a b : Tm) (ha : Closed a) (hb : Closed b) :
    inst (node1Body a) b = node2 a b := by
  simp [node1Body, node2, inst, sub, up, push, ren, ha.sub_eq, hb.ren_eq]

theorem node_inst3 (a b c : Tm) (ha : Closed a) (hb : Closed b) (hc : Closed c) :
    inst (node2Body a b) c = node3 a b c := by
  simp [node2Body, node3, inst, sub, up, push, ha.sub_eq, hb.sub_eq, hc.ren_eq]

theorem node_inst4 (a b c d : Tm)
    (ha : Closed a) (hb : Closed b) (hc : Closed c) (_hd : Closed d) :
    inst (node3Body a b c) d =
      app (app d (app (app a c) d)) (app (app b c) d) := by
  simp [node3Body, inst, sub, push, ha.sub_eq, hb.sub_eq, hc.sub_eq]

theorem node_eval_closed (a b c d : Tm)
    (ha : Closed a) (hb : Closed b) (hc : Closed c) (hd : Closed d) :
    Steps (app (app (app (app node a) b) c) d)
      (app (app d (app (app a c) d)) (app (app b c) d)) := by
  have ha1 := node_inst1 a ha
  have ha2 := node_inst2 a b ha hb
  have ha3 := node_inst3 a b c ha hb hc
  have ha4 := node_inst4 a b c d ha hb hc hd
  refine Steps.trans (Steps.left (Steps.left (Steps.left Steps.beta))) ?_
  rw [ha1]
  refine Steps.trans (Steps.left (Steps.left Steps.beta)) ?_
  change Steps (app (app (inst (node1Body a) b) c) d)
    (app (app d (app (app a c) d)) (app (app b c) d))
  rw [ha2]
  refine Steps.trans (Steps.left Steps.beta) ?_
  change Steps (app (inst (node2Body a b) c) d)
    (app (app d (app (app a c) d)) (app (app b c) d))
  rw [ha3]
  refine Steps.trans Steps.beta ?_
  change Steps (inst (node3Body a b c) d)
    (app (app d (app (app a c) d)) (app (app b c) d))
  rw [ha4]
  exact Steps.refl

theorem leaf_eval (a b : Tm) (ha : Closed a) :
    Steps (app (app leaf a) b) a := by
  unfold leaf
  refine Steps.trans (Steps.left Steps.beta) ?_
  have hi : inst (lam (var 1)) a = lam a := by
    simp [inst, sub, up, push, ha.ren_eq]
  rw [hi]
  refine Steps.trans Steps.beta ?_
  change Steps (sub (push b var) a) a
  rw [ha.sub_eq]
  exact Steps.refl

theorem fold_eval (a b : Tm) (ha : Closed a) :
    Steps (app (app fold a) b)
      (app (app mkApp (app (app mkApp (code node)) a)) b) := by
  have hm : Closed mkApp := by
    simp [Closed, Scoped, mkApp, node, nodeBody, leaf]
  unfold fold
  refine Steps.trans (Steps.left Steps.beta) ?_
  have hi :
      inst (lam (app (app mkApp (app (app mkApp (code node)) (var 1))) (var 0))) a =
        lam (app (app mkApp (app (app mkApp (code node)) a)) (var 0)) := by
    simp [inst, sub, up, (code_closed node).sub_eq, hm.sub_eq, ha.ren_eq]
  rw [hi]
  refine Steps.trans Steps.beta ?_
  have hj :
      inst (app (app mkApp (app (app mkApp (code node)) a)) (var 0)) b =
        app (app mkApp (app (app mkApp (code node)) a)) b := by
    simp [inst, sub, push, ha.sub_eq, (code_closed node).sub_eq, hm.sub_eq]
  rw [hj]
  exact Steps.refl

theorem mkApp_closed : Closed mkApp := by
  simp [Closed, Scoped, mkApp, node, nodeBody, leaf]

theorem fold_closed : Closed fold := by
  have hc : Scoped 2 (code node) := (code_closed node).scoped 2
  have hm : Scoped 2 mkApp := mkApp_closed.scoped 2
  unfold fold Closed
  change Scoped 2 (app (app mkApp (app (app mkApp (code node)) (var 1))) (var 0))
  refine ⟨?_, by simp [Scoped]⟩
  refine ⟨hm, ?_⟩
  exact ⟨⟨hm, hc⟩, by simp [Scoped]⟩

theorem diag_closed : Closed diag := by
  have hm : Scoped 1 mkApp := mkApp_closed.scoped 1
  have hc : Scoped 1 (code leaf) := (code_closed leaf).scoped 1
  have hf : Scoped 1 fold := fold_closed.scoped 1
  unfold diag Closed
  change Scoped 1 (app (app mkApp (var 0)) (app (app (var 0) (code leaf)) fold))
  refine ⟨?_, ?_⟩
  · exact ⟨hm, by simp [Scoped]⟩
  · exact ⟨⟨by simp [Scoped], hc⟩, hf⟩

theorem quote_tree : ∀ T : BTree,
    Steps (app (app (treeCode T) (code leaf)) fold) (code (treeCode T))
  | .leaf => by
      simpa [treeCode] using leaf_eval (code leaf) fold (code_closed leaf)
  | .node l r => by
      have hl := quote_tree l
      have hr := quote_tree r
      have hn := node_eval_closed (treeCode l) (treeCode r) (code leaf) fold
        (treeCode_closed l) (treeCode_closed r) (code_closed leaf) fold_closed
      refine hn.trans ?_
      have hchildren :
          Steps
            (app (app fold (app (app (treeCode l) (code leaf)) fold))
              (app (app (treeCode r) (code leaf)) fold))
            (app (app fold (code (treeCode l))) (code (treeCode r))) :=
        (Steps.left (Steps.right hl)).trans (Steps.right hr)
      refine hchildren.trans ?_
      have hf := fold_eval (code (treeCode l)) (code (treeCode r))
        (code_closed (treeCode l))
      refine hf.trans ?_
      exact (Steps.left (Steps.right (mkApp_code node (treeCode l)))).trans
        (mkApp_code (app node (treeCode l)) (treeCode r))

theorem diag_inst (a : Tm) :
    inst (app (app mkApp (var 0)) (app (app (var 0) (code leaf)) fold)) a =
      app (app mkApp a) (app (app a (code leaf)) fold) := by
  simp [inst, sub, push, (code_closed leaf).sub_eq,
    fold_closed.sub_eq, mkApp_closed.sub_eq]

theorem diag_spec (t : Tm) :
    Steps (.app diag (code t)) (code (.app t (code t))) := by
  unfold diag
  refine Steps.trans Steps.beta ?_
  rw [diag_inst (code t)]
  refine Steps.trans (Steps.right (quote_tree (enc t))) ?_
  exact mkApp_code t (code t)

end HP
