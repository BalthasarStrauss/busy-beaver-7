(* BEC7_2136.v — 3 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2136) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2136_00 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1LE_1LB1RD_---1LC_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_0LD1RE_1RB1LD_---1RC_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2136_01 : ~halts (TM_from_str "1RB0RB_1LC0RB_0LD1LC_1RA0LE_1LF0RE_0LA---_------") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2136_02 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1RC0RF_---1RE_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1LC0LF_---1LE_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
