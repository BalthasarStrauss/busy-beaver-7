(* BEC7_114.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 114) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_114_00 : ~halts (TM_from_str "1RB0LA_1LC1LE_1LD1LC_1LA1RF_---0RD_1RD0RG_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RE_1RD1RC_1RA1LF_---0LD_1LD0LG_1RA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_114_01 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0RC_0LE0RE_0LF---_0RA0LG_0LA1LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_114_02 : ~halts (TM_from_str "1RB0LA_1RC1RB_1LD0LE_---1LA_1LB0RF_1RG0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LB_1RD0RE_---1RA_1RB0LF_1LG0LA_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=3 qL=- d1=010 *)
Lemma bec7_114_03 : ~halts (TM_from_str "1RB0LB_1LC0LD_1RF1LA_---1LE_0RA0RF_1RB1RG_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RD_1LF1RA_---1RE_0LA0LF_1LB1LG_0LC0RC")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 3%nat C B (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_114_04 : ~halts (TM_from_str "1RB0LB_1LC1LB_1RD0LC_0RD0RE_1LF1RE_0LG1LA_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_114_05 : ~halts (TM_from_str "1RB0LB_1LC1RB_1LD0LC_0RE1RA_1RG1RF_0RG---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LB_1RD0RC_0LE1LA_1LG1LF_0LG---_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_114_06 : ~halts (TM_from_str "1RB0LB_1RC0RC_1LD0RB_0LA1LE_0LG1RF_---0LB_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LC_1RD0LB_0RA1RE_0RG1LF_---0RB_0RE1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B E E (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_114_07 : ~halts (TM_from_str "1RB0LB_1RC1LA_0LC0RD_1RE---_1LB0RF_1RG1LF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RA_0RC0LD_1LE---_1RB0LF_1LG1RF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_114_08 : ~halts (TM_from_str "1RB0LB_1RC1LA_1RD1RG_1LB1RE_1LF0RE_0LF0RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RA_1LD1LG_1RB1LE_1RF0LE_0RF0LC_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_114_09 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RF_---1LE_1RC0LE_0RG1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LF_---1RE_1LC0RE_0LG1LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_114_10 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA---_1LB1LE_1RF1LE_0RG0RF_0LD0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_114_11 : ~halts (TM_from_str "1RB0LC_0RC---_0LD1RC_1RE1LD_0LF0RE_0RD1LG_0LA0LB") c0.
Proof. solve_bec7_vm 1000%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_114_12 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LA_1RE0RF_1RB1RC_1LD1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RA_1LE0LF_1LB1LC_1RD1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_114_13 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RD0LA_1RE0RF_1RB1RC_---1RG_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LG_0LD0RA_1LE0LF_1LB1LC_---1LG_1LB1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1000 *)
Lemma bec7_114_14 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LF0LD_1LA0LE_0RB1RF_1RB0RG_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1;0;0;0] [1;0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_114_15 : ~halts (TM_from_str "1RB0LC_1LC1LB_1RD0LB_1LF0RE_0RD1RE_1LA0LG_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_114_16 : ~halts (TM_from_str "1RB0LC_1LC1LD_1RF0LD_1RE0LB_0LA---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=1 *)
Lemma bec7_114_17 : ~halts (TM_from_str "1RB0LC_1LC1LG_1RE0LD_0LC0LB_1RF1LE_0RA0RF_---0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_114_18 : ~halts (TM_from_str "1RB0LC_1RC---_1RD1LF_1RE0RD_0LA0RG_1LC0LF_1LC0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_114_19 : ~halts (TM_from_str "1RB0LC_1RC0RA_0LD1RE_0RA1LD_0RF0RE_1RG---_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LA_0RD1LE_0LA1RD_0LF0LE_1LG---_0LA0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_114_20 : ~halts (TM_from_str "1RB0LD_0LC0LF_0LD1LB_0LE1LB_1RF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_114_21 : ~halts (TM_from_str "1RB0LD_0LC0RB_1RA1LA_1LF0LE_1RE1LD_1RG---_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_114_22 : ~halts (TM_from_str "1RB0LD_0LC0RE_0LF0RD_1LA1RB_0RB0LD_1LG---_1RC0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_114_23 : ~halts (TM_from_str "1RB0LD_0LC1RF_---1LD_0LE1LG_1LA1LE_1LA0RF_1RE0LB") c0.
Proof. solve_bec7_vm 1000%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_114_24 : ~halts (TM_from_str "1RB0LD_0RC0RA_1RD1RF_1LE1RD_1LB0LE_0RC0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LA_1LD1LF_1RE1LD_1RB0RE_0LC0LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
