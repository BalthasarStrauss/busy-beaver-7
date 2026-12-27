(* BEC7_2105.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2105) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2105_00 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LD1RE_1LB0LF_---1LG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2105_01 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE0LF_1LA---_1LG1LG_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2105_02 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1RE1LF_0LD---_1LG1RG_1LA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_2105_03 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LD0RF_1RG1LE_1RC0LE_1RA0RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LA_0RD0LF_1LG1RE_1LC0RE_1LA0LF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2105_04 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LD---_1RE1RD_1LF0RE_0LF0LG_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LE_1RD---_1LE1LD_1RF0LE_0RF0RG_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2105_05 : ~halts (TM_from_str "1RB0RE_0LB1LC_1LD1LF_1RA0LC_0RA1RD_0RB1LG_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_2105_06 : ~halts (TM_from_str "1RB0RE_0LC0LF_0LD1LC_1RE0LC_1RA0RA_---1LG_---0RC") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=10 d1=11 *)
Lemma bec7_2105_07 : ~halts (TM_from_str "1RB0RE_0LC0LF_0LD1LC_1RE0LC_1RA0RA_1RB0LG_---0RF") c0.
Proof. solve_bec7_vm 1000%N 0%nat C A A [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_2105_08 : ~halts (TM_from_str "1RB0RE_0LC1LF_0RD1LC_1RE0LB_1RA1LD_0RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RF_0LD1RC_1LE0RB_1LA1RD_0LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2105_09 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RC_1RA1RG_1LF0RE_0LF0LD_0RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1RD1LC_1LA1LG_1RF0LE_0RF0RD_0LE1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2105_10 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD0RC_0LD1LA_1RF0LC_0RG1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LA_1RD0LC_0RD1RA_1LF0RC_0LG1LA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2105_11 : ~halts (TM_from_str "1RB0RE_1LC---_1LF1LD_1LE1RD_1RC1RA_1LG0RF_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1RF1RD_1RE1LD_1LC1LA_1RG0LF_0RG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2105_12 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RA1LD_1LC0LF_1RC0RA_0RA0LG_1RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2105_13 : ~halts (TM_from_str "1RB0RE_1LC0RG_0LC1LD_1LE0LA_1RF0RF_1LA1RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_0RC1RD_1RE0RA_1LF0LF_1RA1LE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_2105_14 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LA0LD_1LB0LG_1LC0RF_1LA1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RA0RD_1RB0RG_1RC0LF_1RA1LB_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D G [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2105_15 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD1RC_0RB0LD_1RF0RG_1LC1LE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD1LC_0LB0RD_1LF0LG_1RC1RE_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2105_16 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RD0RF_1RG1RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LD0LF_1LG1LE_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2105_17 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LE1RF_1LC1RA_1RG0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RE1LF_1RC1LA_1LG0LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2105_18 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE0LC_1RA1RF_0LG---_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE0RC_1LA1LF_0RG---_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2105_19 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RF_1RD---_1RG1LF_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LF_1LD---_1LG1RF_0RA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2105_20 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA1RF_1RD---_1LG0LB_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA1LF_1LD---_1RG0RB_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=001 *)
Lemma bec7_2105_21 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RA0LD_1LC0LF_1RA0RG_1LD0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1LA0RD_1RC0RF_1LA0LG_1RD0RF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2105_22 : ~halts (TM_from_str "1RB0RE_1RC0LA_0RD0RG_0RE---_1LF1RE_0LA0LF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RA_0LD0LG_0LE---_1RF1LE_0RA0RF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2105_23 : ~halts (TM_from_str "1RB0RE_1RC0LB_0LC0LD_1RA1LD_0RF1RE_1RG---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RB_0RC0RD_1LA1RD_0LF1LE_1LG---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_2105_24 : ~halts (TM_from_str "1RB0RF_0LC1RE_---1LD_1LA0LG_0RE0RF_1RB1RC_1RB0LD") c0.
Proof. solve_bec7_vm 1000%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.
