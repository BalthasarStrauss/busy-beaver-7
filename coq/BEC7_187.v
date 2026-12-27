(* BEC7_187.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 187) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_187_00 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RE1LA_---0RB_1RG1RF_1RE0RF_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LD_0LE1RA_---0LB_1LG1LF_1LE0LF_0RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_187_01 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE1LA_---0RC_1RF0RE_1RG1RE_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE1RA_---0LC_1LF0LE_1LG1LE_0RC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_187_02 : ~halts (TM_from_str "1RB0LA_1RC1RB_1LD0LE_0RC1LA_1RF0RD_1RG---_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LB_1RD0RE_0LC1RA_1LF0LD_1LG---_1RB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_187_03 : ~halts (TM_from_str "1RB0LA_1RC1RF_0LD0RG_0RF0LE_---1LD_1LA1RF_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LF_0RD0LG_0LF0RE_---1RD_1RA1LF_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_187_04 : ~halts (TM_from_str "1RB0LA_1RC1RF_0LD1LE_1RG1LA_1LF0RE_1RB1RD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LF_0RD1RE_1LG1RA_1RF0LE_1LB1LD_1RC---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_187_05 : ~halts (TM_from_str "1RB0LB_0RC1LA_1RD1RG_1LB0RE_1LF1RE_0RC0LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RA_1LD1LG_1RB0LE_1RF1LE_0LC0RF_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_187_06 : ~halts (TM_from_str "1RB0LB_1LA0RC_1RC0LD_1RF0RE_1RD---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RA0LC_1LC0RD_1LF0LE_1LD---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_187_07 : ~halts (TM_from_str "1RB0LB_1LC1RD_1RE1LA_0LE0RB_1LF0RC_---0LG_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LD_1LE1RA_0RE0LB_1RF0LC_---0RG_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_187_08 : ~halts (TM_from_str "1RB0LB_1RC0RF_0RD1RE_1LB1RD_1LA---_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LF_0LD1LE_1RB1LD_1RA---_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_187_09 : ~halts (TM_from_str "1RB0LC_0LC---_1RF0RD_1RE1LC_1RC0RA_1LG1RF_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC---_1LF0LD_1LE1RC_1LC0LA_1RG1LF_1RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_187_10 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA1RD_0LE1RG_---1LC_0RB1RA_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=10 *)
Lemma bec7_187_11 : ~halts (TM_from_str "1RB0LC_0RC1LD_1LC0RB_0LE---_0LF1LD_1RG1LF_0LG0RA") c0.
Proof. solve_bec7_vm 1000%N 0%nat E B B (@nil Sym) (@nil Sym) [1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_187_12 : ~halts (TM_from_str "1RB0LC_0RC1RB_1RD1LA_1RE---_1LF0RA_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_1LD1RA_1LE---_1RF0LA_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_187_13 : ~halts (TM_from_str "1RB0LC_0RC1RG_0LD1LF_1RE0LC_1RF0RC_1LA0RE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LG_0RD1RF_1LE0RC_1LF0LC_1RA0LE_---1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_187_14 : ~halts (TM_from_str "1RB0LC_1LA1LE_0LD1LC_1RA1LG_1RF0LE_0RF0RA_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_187_15 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LG_1LE1RC_0RA0LE_1LC0RC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD1RG_1RE1LC_0LA0RE_1RC0LC_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_187_16 : ~halts (TM_from_str "1RB0LC_1LB1LA_0LD1LD_1RE1LC_0RF0RG_0RA0RE_---0RB") c0.
Proof. solve_bec7_vm 500%N 2%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_187_17 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LD1LC_0LE1LG_1LA0LG_0RB0RD_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;0;0;1] [0;1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_187_18 : ~halts (TM_from_str "1RB0LD_0LC1LE_0RE0LD_1LA---_1RF1LE_0LG0RF_0RB1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_187_19 : ~halts (TM_from_str "1RB0LD_0RC---_1RD0RA_1RE1RB_1LF1RE_0LG0LF_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1LD0LA_1LE1LB_1RF1LE_0RG0RF_1RB1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=10 *)
Lemma bec7_187_20 : ~halts (TM_from_str "1RB0LD_0RC1RA_0LD1RF_1LE0RG_0LF0LE_0RB1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LA_0RD1LF_1RE0LG_0RF0RE_0LB1LD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_187_21 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RF_1LE1RF_1RB0LE_0RG1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LF_1RE1LF_1LB0RE_0LG1LA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_187_22 : ~halts (TM_from_str "1RB0LD_1LC0LB_0RF0RA_1RE0RF_1LB1RE_1RD1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RB_0LF0LA_1LE0LF_1RB1LE_1LD1LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_187_23 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LA1RA_1LA1LE_1LA1LG_0RB1RA_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat D F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_187_24 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LD1LC_0LE1LG_1RF0LE_0RF1LA_---0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
