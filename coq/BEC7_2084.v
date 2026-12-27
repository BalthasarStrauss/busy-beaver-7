(* BEC7_2084.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2084) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2084_00 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RF_1LE0RE_0LF0LE_0RG1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LF_1RE0LE_0RF0RE_0LG1LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2084_01 : ~halts (TM_from_str "1RB0RD_0RC1RF_0LD---_1LE1RD_1LA0LE_0RG1LF_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LF_0RD---_1RE1LD_1RA0RE_0LG1RF_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=4 qL=- d1=0011 *)
Lemma bec7_2084_02 : ~halts (TM_from_str "1RB0RD_0RC1RF_1LD1RE_0LE0LD_0RA0LC_0RG0RD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LF_1RD1LE_0RE0RD_0LA0RC_0LG0LD_1RE---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 4%nat A C (@nil Sym) (@nil Sym) [0;0;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2084_03 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LE0LD_0LE0LG_1RF1LC_1LA0RF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2084_04 : ~halts (TM_from_str "1RB0RD_1LC1RC_0RF0RD_1LE1RD_1LA0LE_---1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_0LF0LD_1RE1LD_1RA0RE_---1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_2084_05 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LA1LG_1RF1RE_0RD1RD_1LC---_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_1RA1RG_1LF1LE_0LD1LD_1RC---_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_2084_06 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LD1RF_0RG1RE_0LF0LE_0RA1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LG_0RD1LF_0LG1LE_0RF0RE_0LA1RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2084_07 : ~halts (TM_from_str "1RB0RE_0LC1RG_1RD1LC_---1RA_1RF1RE_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LG_1LD1RC_---1LA_1LF1LE_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1000 *)
Lemma bec7_2084_08 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0RG_1RA0LF_1RC0LD_0LF1LC_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1RD0LG_1LA0RF_1LC0RD_0RF1RC_0LC0RC")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat C D (@nil Sym) (@nil Sym) [1;1;0;0] [1;0;0;0] [1;0;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2084_09 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1RD0RF_---1RG_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1LD0LF_---1LG_1RD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2084_10 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD---_1RA1LD_0RF1RE_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LG_1RD---_1LA1RD_0LF1LE_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2084_11 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RE0LD_0LC1LB_0LB1RF_1RB1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0LE0RD_0RC1RB_0RB1LF_1LB1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2084_12 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LC0LD_1LE0LF_1RA1RG_1LD0RE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LB_0RC0RD_1RE0RF_1LA1LG_1RD0LE_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2084_13 : ~halts (TM_from_str "1RB0RE_1LC0RF_0RE0LD_0LC0LF_0RB1RA_1RB1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_0LE0RD_0RC0RF_0LB1LA_1LB1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_2084_14 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RE0LD_1RA0LC_0RF---_1LA1RG_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LE0RD_1LA0RC_0LF---_1RA1LG_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2084_15 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD1RC_0RB0LD_0RF0RG_0LA1LD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD1LC_0LB0RD_0LF0LG_0RA1RD_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2084_16 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE1LB_1RA0RF_1LE1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE1RB_1LA0LF_1RE1LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2084_17 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD1RB_1LE0LE_1RF0LD_1LC0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD1LB_1RE0RE_1LF0RD_1RC0LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2084_18 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD---_1RA1LD_0RF1RE_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD---_1LA1RD_0LF1LE_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_2084_19 : ~halts (TM_from_str "1RB0RE_1RC1LF_0LD0RG_0LF1LE_---1LC_1LB0RA_1RB0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2084_20 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD1RC_0LE0LD_1RA1LE_0RC1RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LG_1RD1LC_0RE0RD_1LA1RE_0LC1LF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2084_21 : ~halts (TM_from_str "1RB0RF_0RC1LF_0LD---_0LD0LE_1RA1LE_1RG1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RF_0RD---_0RD0RE_1LA1RE_1LG1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2084_22 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RE_1RE---_1LA0LB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LE_1LE---_1RA0RB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2084_23 : ~halts (TM_from_str "1RB0RF_1LC0LA_1LF1LD_0LE---_1LC0LD_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=011 *)
Lemma bec7_2084_24 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD0LB_1RE1LA_1RF---_1LG0RE_0LG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1;1] [0;0;1] 5000%N. Qed.
