(* BEC7_016.v — 1 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 16) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_016_00 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0RB_1RC0LE_0LA1LC_1RC1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0LB_1LC0RE_0RA1RC_1LC1LA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
