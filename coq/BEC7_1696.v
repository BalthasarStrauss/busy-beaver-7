(* BEC7_1696.v — 4 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1696) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1696_00 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RD0LC_0LE0RG_0RC1RF_1LD---_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1LD0RC_0RE0LG_0LC1LF_1RD---_0LA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1696_01 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RC_1LE0LD_0RE1RF_0RG0LE_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LC_1RE0RD_0LE1LF_0LG0RE_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1696_02 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0RB_1RF0LE_0LD1LC_1RC1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0LB_1LF0RE_0RD1RC_1LC1LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1696_03 : ~halts (TM_from_str "1RB1RG_1RC1RG_1LD0RB_1LF0LE_0LD1LC_0RG---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LG_1RD0LB_1RF0RE_0RD1RC_0LG---_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
