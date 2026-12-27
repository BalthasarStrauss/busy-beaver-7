(* BEC7_1079.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1079) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1079_00 : ~halts (TM_from_str "1RB1RF_0LC1LF_0LD1LC_0RE0LC_1RA1RA_0RA0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1RF_0RD1RC_0LE0RC_1LA1LA_0LA0LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1079_01 : ~halts (TM_from_str "1RB1RF_0LC1RG_1RA1RD_1LE0RD_0LE1LC_1LA0RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LG_1LA1LD_1RE0LD_0RE1RC_1RA0LB_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1079_02 : ~halts (TM_from_str "1RB1RF_0RC---_1RD1LF_1LE1RD_0RF1RA_1LG0RE_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1LD1RF_1RE1LD_0LF1LA_1RG0LE_0RG1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1079_03 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB1RD_1RC0RF_1RG0RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB1LD_1LC0LF_1LG0LA_1LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1079_04 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD1RA_1LB0RF_0LB0LG_1RD0RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD1LA_1RB0LF_0RB0RG_1LD0LF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1079_05 : ~halts (TM_from_str "1RB1RF_0RC0LG_1RD---_1RE1RD_1LF0RA_0LE1LB_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RG_1LD---_1LE1LD_1RF0LA_0RE1RB_0RB0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1079_06 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_0RE0RG_0LE0LA_1LE0RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_0LE0LG_0RE0RA_1RE0LF_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1079_07 : ~halts (TM_from_str "1RB1RF_0RC1RE_0RD1RC_1LE---_1LA1LC_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LE_0LD1LC_1RE---_1RA1RC_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1079_08 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD0RC_0LD0LE_1LF1RF_0RA1RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD0LC_0RD0RE_1RF1LF_0LA1LC_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1079_09 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD1RC_1RE1LA_0LE1LA_1LE0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD1LC_1LE1RA_0RE1RA_1RE0LF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1079_10 : ~halts (TM_from_str "1RB1RF_1LC---_0LC0LD_1RE1RG_0RF1RA_1LD1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_0RC0RD_1LE1LG_0LF1LA_1RD1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1079_11 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RB0LD_0LE1LB_1RA0LD_1RB1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LB0RD_0RE1RB_1LA0RD_1LB1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1079_12 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RE0LD_0LC1LB_0LB1RA_0RG---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0LE0RD_0RC1RB_0RB1LA_0LG---_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1079_13 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LD1RC_1LE0LD_1RA0RF_0RE0LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_1RD1LC_1RE0RD_1LA0LF_0LE0RC_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1079_14 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LC_0RE0LC_0RA1RE_1LF0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RC_0LE0RC_0LA1LE_1RF0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1079_15 : ~halts (TM_from_str "1RB1RF_1LC1RG_1LD1RC_1LE0LD_1RA0RF_0RE0LC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LG_1RD1LC_1RE0RD_1LA0LF_0LE0RC_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1079_16 : ~halts (TM_from_str "1RB1RF_1RC---_0LC1LD_1RF1RE_1LC0RE_0LD1RG_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_0RC1RD_1LF1LE_1RC0LE_0RD1LG_0LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1079_17 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0RC_1LE1RA_0LG1LD_0LG0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_1079_18 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD1LG_0RA0LE_1RA0LC_1RE---_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD1RG_0LA0RE_1LA0RC_1LE---_1RD1LB")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B E (@nil Sym) (@nil Sym) [0;1;1;0] [0;1;0;0] [1;1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1079_19 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD1RB_1LE0LD_0RA0LG_1RF0RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RE_1RD1LB_1RE0RD_0LA0RG_1LF0LB_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D E [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1079_20 : ~halts (TM_from_str "1RB1RF_1RC1LF_1RD0RD_0RE1RD_1LA---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RF_1LD0LD_0LE1LD_1RA---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1079_21 : ~halts (TM_from_str "1RB1RF_1RC1RG_0LC0RD_1LE1RD_1LA0LC_1LC0RF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LG_0RC0LD_1RE1LD_1RA0RC_1RC0LF_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1079_22 : ~halts (TM_from_str "1RB1RG_0LC---_1RD1LC_1RF0LE_0LD1LD_0RF1RG_1RA1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1079_23 : ~halts (TM_from_str "1RB1RG_0LC0LE_0LE1LD_1LC0LD_1LF0RF_1RG---_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RE_0RE1RD_1RC0RD_1RF0LF_1LG---_1LA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1079_24 : ~halts (TM_from_str "1RB1RG_0LC1LA_1RF1LD_0RE0LD_0LA1RC_1LA---_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RA_1LF1RD_0LE0RD_0RA1LC_1RA---_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.
