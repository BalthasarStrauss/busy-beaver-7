(* BEC7_050.v — 1 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 50) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_050_00 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RF_1LF1LE_1RC0LE_0RC1RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LF_1RF1RE_1LC0RE_0LC1LA_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
