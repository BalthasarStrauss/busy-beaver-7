(* BEC7_430.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 430) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_430_00 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RB_1LF1LE_0LE0LC_1LG0RF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD1LB_1RF1RE_0RE0RC_1RG0LF_0RA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_430_01 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RC_1LE0LG_0RD1LF_1RC0LF_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LC_1RE0RG_0LD1RF_1LC0RF_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_430_02 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE0LB_0LF0LG_1RD1LF_0RC1LA") c0.
Proof. solve_bec7_vm 1000%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_430_03 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RF_0RB1LE_1RC0LE_1RG0RG_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LF_0LB1RE_1LC0RE_1LG0LG_1RC0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_430_04 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RE_1LE0LC_0LF0RB_1LG0RC_1LA1RD") c0.
Proof. solve_becpos7_vm 1000%N 0%nat F B (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_430_05 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1RC0LE_0LG1LC_1RC1RA_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1LC0RE_0RG1RC_1LC1LA_1LF0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_430_06 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LD_1RE1LC_0LF0RE_1RA1LB_1RB0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_430_07 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0RF0LE_0LD1LC_1RA0LG_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0LF0RE_0RD1RC_1LA0RG_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_430_08 : ~halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_1LD1RE_0RG1RF_1RB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LC_1LD1RA_1RD1LE_0LG1LF_1LB0LB_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_430_09 : ~halts (TM_from_str "1RB0LA_0LC0RD_1LE0RD_1LE1RF_1LA1RE_1RC0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LD_1RE0LD_1RE1LF_1RA1LE_1LC0LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_430_10 : ~halts (TM_from_str "1RB0LA_0LC1RD_1RB1LC_1RE0RE_1LF1RE_---0RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LD_1LB1RC_1LE0LE_1RF1LE_---0LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_430_11 : ~halts (TM_from_str "1RB0LA_0LC1RD_1RE1LD_1LC0RB_1RG0RF_---0RC_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LD_1LE1RD_1RC0LB_1LG0LF_---0LC_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_430_12 : ~halts (TM_from_str "1RB0LA_0RC1RA_0LD1RE_1LA1RG_0RF---_1RG0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LA_0RD1LE_1RA1LG_0LF---_1LG0LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_430_13 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_0LD1RF_1RB0RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_0RD1LF_1LB0LG_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_430_14 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RG_---1RF_1LB0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LG_---1LF_1RB0LD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_430_15 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RF_1RB1RF_1LD0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LF_1LB1LF_1RD0LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_430_16 : ~halts (TM_from_str "1RB0LA_1LC---_1RE1LD_0RE0LG_1RF1RE_1LG0RD_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_1LE1RD_0LE0RG_1LF1LE_1RG0LD_0LC1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_430_17 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1LF0LF_1RB1RG_0RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1RF0RF_1LB1LG_0LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_430_18 : ~halts (TM_from_str "1RB0LA_1LC0RG_1LE1RD_0RA0RB_---0LF_1LA0LC_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LG_1RE1LD_0LA0LB_---0RF_1RA0RC_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_430_19 : ~halts (TM_from_str "1RB0LA_1LC1RG_0RD1RC_1LE1RE_1LA0RF_0RE0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LG_0LD1LC_1RE1LE_1RA0LF_0LE0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_430_20 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD1RC_0RE0LD_1RF1RA_0LA0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RG_1RD1LC_0LE0RD_1LF1LA_0RA0LA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_430_21 : ~halts (TM_from_str "1RB0LB_1RC0RE_0RD0RG_1RE0LA_1LF1RE_0LA0LF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LE_0LD0LG_1LE0RA_1RF1LE_0RA0RF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_430_22 : ~halts (TM_from_str "1RB0LC_0LC1RE_0LA1LD_1LA0RE_1RD1RF_1RD1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LE_0RA1RD_1RA0LE_1LD1LF_1LD1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_430_23 : ~halts (TM_from_str "1RB0LC_0RC---_1LD1LC_1RE0LD_0RE0RF_1LG1RF_1RF1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_430_24 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LC_1RE1LC_1RF0RB_1RA1RG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RC_1LE1RC_1LF0LB_1LA1LG_---0RE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat E C (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [0;1;1;1] [0;0;0;1] 5000%N. Qed.
