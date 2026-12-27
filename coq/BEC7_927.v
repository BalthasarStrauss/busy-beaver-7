(* BEC7_927.v — 1 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 927) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_927_00 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RC_0LD0LE_1RF1LE_1RA0RB_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LC_0RD0RE_1LF1RE_1LA0LB_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
