(* BEC7_1432.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1432) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1432_00 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0LC_1RF0LA_1RA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0RC_1LF0RA_1LA0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1432_01 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA1RF_1RD0RG_1LE0LB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA1LF_1LD0LG_1RE0RB_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=1 *)
Lemma bec7_1432_02 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD1RC_1LA0LD_0RF0LC_1RA0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD1LC_1RA0RD_0LF0RC_1LA0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1432_03 : ~halts (TM_from_str "1RB0RE_1RC1LD_1LB0RD_1RE1RD_1LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1RD_1RB0LD_1LE1LD_1RF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1432_04 : ~halts (TM_from_str "1RB0RE_1RC1RD_0RD0RD_1LA0RG_1LF1RE_0LA0LF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LD_0LD0LD_1RA0LG_1RF1LE_0RA0RF_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1432_05 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LC0LD_1RA1LD_1RF1RE_1LC0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_0RC0RD_1LA1RD_1LF1LE_1RC0LF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1432_06 : ~halts (TM_from_str "1RB0RF_0LC---_0LC0LD_1RE1LD_1RF1RA_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0RC0RD_1LE1RD_1LF1LA_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1432_07 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1LC_1LE1LG_1RA0LD_0RA1LA_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=11 d1=1 *)
Lemma bec7_1432_08 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA0LC_1RE1RG_0LA1RE_1LC1RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA0RC_1LE1LG_0RA1LE_1RC1LF_1LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1432_09 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE0RD_1RB0LE_1RG0RD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE0LD_1LB0RE_1LG0LD_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1432_10 : ~halts (TM_from_str "1RB0RF_0RC1RA_1LD1RB_0LE1LG_0RF0LD_1LE0RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_1RD1LB_0RE1RG_0LF0RD_1RE0LB_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1432_11 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD1RD_1LE1RA_0RF0LE_0LA0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LB_1RD1LD_1RE1LA_0LF0RE_0RA0LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1432_12 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1RE1LC_1LC---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1LE1RC_1RC---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1432_13 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD1RD_1LE1RA_1RB0LE_---0RE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD1LD_1RE1LA_1LB0RE_---0LE_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1432_14 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD1RD_1LE1RA_1RB0LE_---0RE_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD1LD_1RE1LA_1LB0RE_---0LE_0RD0RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1432_15 : ~halts (TM_from_str "1RB0RF_1LB1RC_1RA0LD_0LC1LE_1LC0RG_---1LA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1LC_1LA0RD_0RC1RE_1RC0LG_---1RA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1432_16 : ~halts (TM_from_str "1RB0RF_1LB1RC_1RE0RD_1LA1RD_0LD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1LC_1LE0LD_1RA1LD_0RD---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1432_17 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LD1RC_0RB0LD_1RA0RG_1LA1RE_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1RD1LC_0LB0RD_1LA0LG_1RA1LE_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1432_18 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LD1RC_0RB0LD_1RA0RG_1LB1RE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1RD1LC_0LB0RD_1LA0LG_1RB1LE_---0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1432_19 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_1LE1RB_1LB---_0RA0RG_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LD0RC_1RE1LB_1RB---_0LA0LG_0RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1432_20 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_1LB0LC_1RB0RE_0LC0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_1RB0RC_1LB0LE_0RC0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1432_21 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_1LB0LG_1RB0RE_0LC0RC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_1RB0RG_1LB0LE_0RC0LC_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D G [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1432_22 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_0LB1RE_0RA1RA_1RG---_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_0RB1LE_0LA1LA_1LG---_0RE1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1432_23 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0RD_1LE1RD_---0RF_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1LD0LD_1RE1LD_---0LF_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_1432_24 : ~halts (TM_from_str "1RB0RF_1RC0LA_1LD---_1LE0LD_1RA0LG_1RG1RE_1LD0RE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat D F (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [1;0;1] [0;1] 5000%N. Qed.
