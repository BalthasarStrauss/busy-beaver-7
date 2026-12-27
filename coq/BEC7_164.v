(* BEC7_164.v — 4 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 164) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0101 *)
Lemma bec7_164_00 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD1LC_1RA0RE_---1LF_0LC0RD_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LB_1RD1RC_1LA0LE_---1RF_0RC0LD_1LF1LA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat D C (@nil Sym) (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_164_01 : ~halts (TM_from_str "1RB1RG_1RC1LE_1RD1LC_0LB0RD_---0LF_1LB0LA_0LG1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_164_02 : ~halts (TM_from_str "1RB1RG_1RC1RA_0LD---_1LF1LE_1LD0LE_1RF0RA_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_0RD---_1RF1RE_1RD0RE_1LF0LA_0LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_164_03 : ~halts (TM_from_str "1RB1RG_1RC1RA_0LD0RF_0RF1LE_1RC0LE_1RA---_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_0RD0LF_0LF1RE_1LC0RE_1LA---_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.
