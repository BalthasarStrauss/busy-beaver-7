(* BEC7_686.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 686) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_686_00 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LD1LC_1RA0LA_1LF0LE_1LG---_1RC0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_686_01 : ~halts (TM_from_str "1RB0RE_1LC0RB_0RD1RC_1LE1RA_1LF1RG_1RC0LF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LB_0LD1LC_1RE1LA_1RF1LG_1LC0RF_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=111 *)
Lemma bec7_686_02 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LE0LD_1LC1LB_1RA1RF_1LD1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0RE0RD_1RC1RB_1LA1LF_1RD1LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat E B (@nil Sym) (@nil Sym) [1;0;1] [1;1;1] [0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_686_03 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1RA1LG_1RF---_1RB0LA_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1LA1RG_1LF---_1LB0RA_1RF0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_686_04 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD1RC_0RB0LD_1RF0RG_1RB0LD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD1LC_0LB0RD_1LF0LG_1LB0RD_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_686_05 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RF_1RD---_0RG0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LF_1LD---_0LG0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=0001 *)
Lemma bec7_686_06 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RA1LD_0RB1RG_1RC1RF_0RC---_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1LA1RD_0LB1LG_1LC1LF_0LC---_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G [1] [0] [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_686_07 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0RD_1LA0RG_1LF1RE_0LA0LF_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1LD0LD_1RA0LG_1RF1LE_0RA0RF_1LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_686_08 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD1RA_1LA0LD_1RC1RF_0LG1RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD1LA_1RA0RD_1LC1LF_0RG1LG_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_686_09 : ~halts (TM_from_str "1RB0RE_1RC0RB_0LC1LD_0LF0LA_1RB1LE_1LE0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=1 *)
Lemma bec7_686_10 : ~halts (TM_from_str "1RB0RE_1RC1RE_1LD1RC_1LA0LD_0RF0LC_1RA0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LE_1RD1LC_1RA0RD_0LF0RC_1LA0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_686_11 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1RC_0RE0LD_1LC1RA_1RC0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1RD1LC_0LE0RD_1RC1LA_1LC0LG_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_686_12 : ~halts (TM_from_str "1RB0RF_0LC1RE_0LE1LD_1LE0RG_1RA0LC_---1LA_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LE_0RE1RD_1RE0LG_1LA0RC_---1RA_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_686_13 : ~halts (TM_from_str "1RB0RF_0RC---_0RD0LC_1LE1RA_1LC1RE_1RE0RG_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_0LD0RC_1RE1LA_1RC1LE_1LE0LG_0RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_686_14 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RA_0RD1LE_1LB1RE_1RE0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1LA_0LD1RE_1RB1LE_1LE0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_686_15 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_1LE---_1RC---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_1RE---_1LC---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_686_16 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE---_0LF0LE_0RG1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE---_0RF0RE_0LG1LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_686_17 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RE_1LC---_0RD1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LE_1RC---_0LD1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_686_18 : ~halts (TM_from_str "1RB0RF_1LC0LA_1LD1RC_1LE0LD_0RF1RC_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RA_1RD1LC_1RE0RD_0LF1LC_1LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_686_19 : ~halts (TM_from_str "1RB0RF_1LC0LB_0RD1LB_1RE1RD_1LC0LF_0RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_0LD1RB_1LE1LD_1RC0RF_0LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_686_20 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1LD_0LB---_1RF1LE_0RG0RF_0LA1RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_686_21 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC0LD_1RE1LE_1RA0LD_1RG---_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC0RD_1LE1RE_1LA0RD_1LG---_0LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_686_22 : ~halts (TM_from_str "1RB0RF_1LC1LD_1LD1LC_1LE0RG_1RA0LC_---0RG_0RA1RE") c0.
Proof. solve_bec7_vm 500%N 4%nat C G G (@nil Sym) (@nil Sym) [0;0;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_686_23 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_0LB0RE_1LF1RF_1RA1RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_0RB0LE_1RF1LF_1LA1LG_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_686_24 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_0LA0RA_0RG1RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_0RA0LA_0LG1LA_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
