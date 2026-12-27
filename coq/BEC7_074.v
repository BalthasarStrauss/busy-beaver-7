(* BEC7_074.v — 9 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 74) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_074_00 : ~halts (TM_from_str "1RB1RF_1LB1RC_---1RD_1LE0RE_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB1LC_---1LD_1RE0LE_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_074_01 : ~halts (TM_from_str "1RB1RF_1LC---_1RD0LC_0RE1RD_1LB1RA_1LD0RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1LD0RC_0LE1LD_1RB1LA_1RD0LG_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=11 *)
Lemma bec7_074_02 : ~halts (TM_from_str "1RB1RF_1LC0RB_0RF1LD_1LE0LD_0RA0LD_1RG1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0LF1RD_1RE0RD_0LA0RD_1LG1LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D E [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_074_03 : ~halts (TM_from_str "1RB1RF_1LC1RB_0RD0LC_0LB1RE_0RA---_1LF0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_0LD0RC_0RB1LE_0LA---_1RF0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_074_04 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LD0RB_0RF0RE_---1LA_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LD_1RD0LB_0LF0LE_---1RA_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_074_05 : ~halts (TM_from_str "1RB1RG_0RC0RB_0LD0RD_0LE---_0RG1LF_1RA0LG_0LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_074_06 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RE1LD_0LE---_1RA1LF_1LE0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_074_07 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0LC_1RE0RB_0RF1RC_1LD1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0RD0RC_1LE0LB_0LF1LC_1RD1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_074_08 : ~halts (TM_from_str "1RB1RG_1RC1RA_0RD1RC_1LE0RC_0LE0LF_1RA1RD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_0LD1LC_1RE0LC_0RE0RF_1LA1LD_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.
