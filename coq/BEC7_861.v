(* BEC7_861.v — 4 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 861) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_861_00 : ~halts (TM_from_str "1RB1RG_1RC0RG_1RD0RB_0LE---_0RF1LE_1RA0LD_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LG_1LD0LB_0RE---_0LF1RE_1LA0RD_0LD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E [1] [1] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_861_01 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0RC_0LD0LE_0RA0LF_1RA1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0LC_0RD0RE_0LA0RF_1LA1RE_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_861_02 : ~halts (TM_from_str "1RB1RG_1RC1RB_0RD---_1LE0RD_0LE0LF_1RA1LF_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_0LD---_1RE0LD_0RE0RF_1LA1RF_1LE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_861_03 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0RB_1RB0LE_0LD1LC_1LA1RA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0LB_1LB0RE_0RD1RC_1RA1LA_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
