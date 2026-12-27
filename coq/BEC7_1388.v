(* BEC7_1388.v — 2 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1388) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1388_00 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1RA_1RE1RD_1LB0RD_0LB1LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RF_1LD1LA_1LE1LD_1RB0LD_0RB1RE_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1388_01 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RF_1RF1LE_1RC0LE_1LC1RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LF_1LF1RE_1LC0RE_1RC1LA_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
