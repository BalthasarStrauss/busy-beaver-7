(* BEC7_644.v — 16 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 644) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_644_00 : ~halts (TM_from_str "1RB1RF_1RC1RA_0LD1RD_1LF1LE_1RC0LE_0RG0RB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LA_0RD1LD_1RF1RE_1LC0RE_0LG0LB_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_644_01 : ~halts (TM_from_str "1RB1RF_1RC1RC_1LD0RE_1LE0LD_1RA0RF_0RE0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LC_1RD0LE_1RE0RD_1LA0LF_0LE0RG_0RB---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A D (@nil Sym) (@nil Sym) [0;1;0;0] [0;0;1;0] [1;0;1;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_644_02 : ~halts (TM_from_str "1RB1RG_0LC---_0RE1LD_0LC0LD_1RF0RB_0RG1RC_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0LE1RD_0RC0RD_1LF0LB_0LG1LC_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_644_03 : ~halts (TM_from_str "1RB1RG_0LC1LE_1RD1LD_0LB---_1RF1LB_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_644_04 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0LC_1LE0RD_0RG1RF_1LC1RF_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD0RC_1RE0LD_0LG1LF_1RC1LF_0LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_644_05 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD1RE_1LB1RD_---0LF_0RG1RF_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD1LE_1RB1LD_---0RF_0LG1LF_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=10 d1=01 *)
Lemma bec7_644_06 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LA0RB_1RA1LE_0LA1LF_0RD0LG_0LD---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E C C [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_644_07 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LA---_0RE1RA_1LF1RE_0LF1LA_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LD_1RA---_0LE1LA_1RF1LE_0RF1RA_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_644_08 : ~halts (TM_from_str "1RB1RG_1LC---_1RD0LC_0RE1RA_1RE0RF_1LG1RF_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1LD0RC_0LE1LA_1LE0LF_1RG1LF_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_644_09 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC0LA_0RB1RF_1RB0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC0RA_0LB1LF_1LB0LD_0RE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=001 *)
Lemma bec7_644_10 : ~halts (TM_from_str "1RB1RG_1LC1LF_---0LD_1LE0LE_1LF0LC_1RG1LD_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G [1] [0] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_644_11 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RD0LC_1LB1RE_0RF1RE_1RB0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LF_0LD0RC_1RB1LE_0LF1LE_1LB0LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_644_12 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD0RA_1LE1RD_1LB0LE_0RA0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_1LD0LA_1RE1LD_1RB0RE_0LA0RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_644_13 : ~halts (TM_from_str "1RB1RG_1RC1LF_0LD0RF_0LD1LE_---0LA_1LA1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RF_0RD0LF_0RD1RE_---0RA_1RA1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_644_14 : ~halts (TM_from_str "1RB1RG_1RC1RA_0LD---_1LF1LE_1LD0LE_1RG0RA_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_0RD---_1RF1RE_1RD0RE_1LG0LA_0LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_644_15 : ~halts (TM_from_str "1RB1RG_1RC1RA_0LD0RA_1LE0RC_1LF0LE_0RB1LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_0RD0LA_1RE0LC_1RF0RE_0LB1RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.
