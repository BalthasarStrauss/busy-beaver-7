(* BEC7_699.v — 5 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 699) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_699_00 : ~halts (TM_from_str "1RB1RG_1RC0RE_0RD1RC_1LE1RA_1LF1LC_0RD0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LE_0LD1LC_1RE1LA_1RF1RC_0LD0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_699_01 : ~halts (TM_from_str "1RB1RG_1RC1LF_0LD0RC_1RB1LE_1RA0LF_1LB0LB_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_699_02 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RF_0RC1LE_1RC0LE_1LC1RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LF_0LC1RE_1LC0RE_1RC1LA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_699_03 : ~halts (TM_from_str "1RB1RG_1RC1RD_0RD1RF_1LE0RD_0LE1LB_0RG---_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LD_0LD1LF_1RE0LD_0RE1RB_0LG---_0RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_699_04 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0RB_1RB0LE_0LD1LC_0LA1RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0LB_1LB0RE_0RD1RC_0RA1LA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
