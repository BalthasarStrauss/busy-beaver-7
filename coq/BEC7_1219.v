(* BEC7_1219.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1219) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1219_00 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LD0RA_1LF1LE_0LF0LE_0RC1LG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LA_0RD0LA_1RF1RE_0RF0RE_0LC1RG_---1RC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_1219_01 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LD1RF_0RG1LE_0LF0LE_0RA1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LA_0RD1LF_0LG1RE_0RF0RE_0LA1RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1219_02 : ~halts (TM_from_str "1RB0RE_0LC0LB_1RE0RD_1LB1RG_1RA1RF_1LC1RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RB_1LE0LD_1RB1LG_1LA1LF_1RC1LF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1219_03 : ~halts (TM_from_str "1RB0RE_0RC---_1RD1RC_1LE0RD_0LE0LF_0LG1LA_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1LD1LC_1RE0LD_0RE0RF_0RG1RA_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1219_04 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1RC0RF_---1LG_0RG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1LC0LF_---1RG_0LG1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1219_05 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1RF_1LE---_1RB0LE_---1RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_1RD1LF_1RE---_1LB0RE_---1LG_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1219_06 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LD1LA_1RA1LE_---1LF_1LC0LG_1LC0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1219_07 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LD1LC_1RA0LA_1LF---_1LG0LE_0RD0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1219_08 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LF0LD_1LE1LB_0RF1RG_1RB1RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LF_0RF0RD_1RE1RB_0LF1LG_1LB1LA_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1219_09 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RF_1RD---_1RG0LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LF_1LD---_1LG0RA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1219_10 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RE1RG_0RG0RF_1RD---_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LE1LG_0LG0LF_1LD---_1RA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1219_11 : ~halts (TM_from_str "1RB0RE_1RC0LB_0LD0RC_0RA1LE_1LF1LA_1LG---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1219_12 : ~halts (TM_from_str "1RB0RE_1RC0RA_0RD1RD_1LB0RG_1LF0RE_0LF0LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_0LD1LD_1RB0LG_1RF0LE_0RF0RA_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1219_13 : ~halts (TM_from_str "1RB0RE_1RC0RE_1LD1RC_1LA0LD_1RF0LB_1RA0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LE_1RD1LC_1RA0RD_1LF0RB_1LA0LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1219_14 : ~halts (TM_from_str "1RB0RF_0LC1RE_0LD1LD_1LA0LA_0RE0RA_0LC1RG_---1RF") c0.
Proof. solve_bec7_vm 1000%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1219_15 : ~halts (TM_from_str "1RB0RF_0RC0RB_1LD0RD_1LE1RA_0LE0LA_0LC0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LB_1RD0LD_1RE1LA_0RE0RA_0RC0LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E A [1] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1219_16 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD---_1LE1LG_1RA0LD_0RA1RE_0RB1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1219_17 : ~halts (TM_from_str "1RB0RF_0RC1LG_1LD0LB_1LE1LB_1RA0LD_0RA1RE_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_1219_18 : ~halts (TM_from_str "1RB0RF_0RC1RA_0RD0RE_1LE0RD_0LE1LF_1RB0RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0LD0LE_1RE0LD_0RE1RF_1LB0LG_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1219_19 : ~halts (TM_from_str "1RB0RF_1LC0LA_1LE1LD_1LC0LB_1RF---_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1219_20 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC0LD_1RE0LE_1RA1RB_1RG---_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC0RD_1LE0RE_1LA1LB_1LG---_1RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1219_21 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD1RC_0RE0LD_1LC1RA_1RB0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD1LC_0LE0RD_1RC1LA_1LB0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1219_22 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_1RB0RA_1RG1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_1LB0LA_1LG1LA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1219_23 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RD0LC_1LB1RD_1RB0RA_1LE1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_0LD0RC_1RB1LD_1LB0LA_1RE1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1219_24 : ~halts (TM_from_str "1RB0RF_1RC0RD_0RD0RB_1RE0RG_1RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LD_0LD0LB_1LE0LG_1LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
