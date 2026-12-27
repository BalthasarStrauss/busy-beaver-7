(* BEC7_1601.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1601) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1601_00 : ~halts (TM_from_str "1RB0LA_0RC1LG_0LD1RF_1RE0RD_1LE1LA_---0RD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RG_0RD1LF_1LE0LD_1RE1RA_---0LD_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1601_01 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_1LF0RG_---1LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_1RF0LG_---1RB_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1601_02 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0LF_1RB0RF_0RG---_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0RF_1LB0LF_0LG---_0LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1601_03 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA1LD_1RB0RF_1RG0RD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA1RD_1LB0LF_1LG0LD_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1601_04 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA1RA_0LF0RF_0RG1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA1LA_0RF0LF_0LG1LC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=011 *)
Lemma bec7_1601_05 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1RB_1LA1RE_1LD1RF_1RB0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_1RD1LB_1RA1LE_1RD1LF_1LB0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1601_06 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD0RF_1LE1RE_0RC0LD_1LA1RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD0LF_1RE1LE_0LC0RD_1RA1LF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1601_07 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LE0LD_1LA1RG_---0RF_0RD0RF_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LB_0RE0RD_1RA1LG_---0LF_0LD0LF_1LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1601_08 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0RD_1RF0RF_0LC1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE0LD_1LF0LF_0RC1LG_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1601_09 : ~halts (TM_from_str "1RB0LA_1LC1LG_1RD0LB_1RE1LD_1RF0RE_0LA0RE_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1601_10 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RF1LA_1RF1RE_0RC---_1LG0RF_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LD_0LF1RA_1LF1LE_0LC---_1RG0LF_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1601_11 : ~halts (TM_from_str "1RB0LB_0LC1LB_0LF0LD_1LE1LF_1LA---_1RG0LF_0RG0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1601_12 : ~halts (TM_from_str "1RB0LB_0RC1LA_1RD1RG_1LB1RE_1LF0RE_0LF0RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RA_1LD1LG_1RB1LE_1RF0LE_0RF0LC_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1601_13 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RA1LD_1RE---_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1601_14 : ~halts (TM_from_str "1RB0LB_1RC---_0LD1LG_0RE0LE_1RF1LF_1LC0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1601_15 : ~halts (TM_from_str "1RB0LB_1RC0RC_1LD0RB_0LA1LE_0LG0RF_---1LD_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LC_1RD0LB_0RA1RE_0RG0LF_---1RD_0RE1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B E E (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1601_16 : ~halts (TM_from_str "1RB0LB_1RC1LF_0RD0RG_1RE0RF_1LF1RE_0LA0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RF_0LD0LG_1LE0LF_1RF1LE_0RA0RF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1601_17 : ~halts (TM_from_str "1RB0LB_1RC1RE_1RD0RC_1LE1RG_0LA1LF_0LD1LE_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1601_18 : ~halts (TM_from_str "1RB0LB_1RC1RE_1RD0RG_0RE1RC_1LF0RE_0LF0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LE_1LD0LG_0LE1LC_1RF0LE_0RF0RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1601_19 : ~halts (TM_from_str "1RB0LC_0LA1LF_1RD1LG_1RE0RD_0LE1LB_1RD1LF_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1601_20 : ~halts (TM_from_str "1RB0LC_0RC1RG_0LD1LE_1LE---_1RF0RF_1LA1LF_1LA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=10 d1=1 *)
Lemma bec7_1601_21 : ~halts (TM_from_str "1RB0LC_1LC1RA_---1LD_1RD1RE_0RA0RF_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_---1RD_1LD1LE_0LA0LF_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G A [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1601_22 : ~halts (TM_from_str "1RB0LC_1RC0LE_0LA1LD_1LA0RG_1RD1RF_1RG---_1RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RE_0RA1RD_1RA0LG_1LD1LF_1LG---_1LD1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1601_23 : ~halts (TM_from_str "1RB0LC_1RC0RC_0LD1RE_0RA1LD_0RF0RE_0RG---_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LC_0RD1LE_0LA1RD_0LF0LE_0LG---_1RA0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1601_24 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RA1LB_1LE---_1RF1RG_1RG0LF_0RG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
