(* BEC7_702.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 702) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_702_00 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1LE_1LA0RA_0RF1RG_---1RE_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1RE_1RA0LA_0LF1LG_---1LE_0RG0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_702_01 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA---_---1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA---_---1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_702_02 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RE_1RB1RF_1RB0RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LE_1LB1LF_1LB0LD_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_702_03 : ~halts (TM_from_str "1RB0LA_1LB1RC_0RG1LD_1RE0LD_0RC0RF_1RG---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB1LC_0LG1RD_1LE0RD_0LC0LF_1LG---_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_702_04 : ~halts (TM_from_str "1RB0LA_1LC0LF_1LA1LD_0LE---_0RF1LA_0RF1RG_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RF_1RA1RD_0RE---_0LF1RA_0LF1LG_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_702_05 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LC1LD_0RE1RA_1LA1RF_1RD1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LB_0RC1RD_0LE1LA_1RA1LF_1LD1LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_702_06 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0LB_1LF0RG_1LA1RF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE0RB_1RF0LG_1RA1LF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_702_07 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0RD_1RF0RG_0LC0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE0LD_1LF0LG_0RC0LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_702_08 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0RD_1RF1RD_0LC0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE0LD_1LF1LD_0RC0LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_702_09 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0RF_1RF1RG_0LC0RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE0LF_1LF1LG_0RC0LD_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_702_10 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0RG_1RF0LB_1LA1RE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE0LG_1LF0RB_1RA1LE_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_702_11 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RE1LA_0RG1LC_---1RF_1LG0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LE1RA_0LG1RC_---1LF_1RG0LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_702_12 : ~halts (TM_from_str "1RB0LA_1LC1LD_---1LA_1LG1RE_---0RF_0RG1RD_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RD_---1RA_1RG1LE_---0LF_0LG1LD_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_702_13 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE1LA_---0RC_1RF0RG_1RG1RE_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE1RA_---0LC_1LF0LG_1LG1LE_0RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_702_14 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RG_1LF0LE_0LD1RD_1LG1LC_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1RD0LG_1RF0RE_0RD1LD_1RG1RC_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_702_15 : ~halts (TM_from_str "1RB0LA_1RC1RB_1LD0LE_0RB1LA_1LB0RF_1RG0RC_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LB_1RD0RE_0LB1RA_1RB0LF_1LG0LC_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_702_16 : ~halts (TM_from_str "1RB0LA_1RC1RF_0LD0RE_0RG1LA_1LE0RF_1RB0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LF_0RD0LE_0LG1RA_1RE0LF_1LB0LD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_702_17 : ~halts (TM_from_str "1RB0LB_1LC0LG_1RD0LC_1RE1LD_0LF0RE_1RD1LA_---1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_702_18 : ~halts (TM_from_str "1RB0LB_1LC0RA_0LC1LD_0LE0LG_1RF0LE_0RF0RA_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_702_19 : ~halts (TM_from_str "1RB0LB_1LC1LD_1RE1RA_1RC1LB_1RB1RF_0LD0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat B F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_702_20 : ~halts (TM_from_str "1RB0LB_1RC1LG_0LD0RC_1RA0LE_---1LF_0RC0LG_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_702_21 : ~halts (TM_from_str "1RB0LC_0LA0RG_1LD1LE_0LE---_1LF0LE_1RG1LE_0RA0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E B G [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=0 d1=11 *)
Lemma bec7_702_22 : ~halts (TM_from_str "1RB0LC_0LA1RG_1RD---_1LE1LD_1RB1LF_0LD0LF_0RB0RG") c0.
Proof. solve_bec7_vm 1000%N 0%nat D G B [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_702_23 : ~halts (TM_from_str "1RB0LC_0LC0LB_0RD1RC_0RE0RF_1LF1RD_1LG1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RB_0LD1LC_0LE0LF_1RF1LD_1RG1LA_1RB---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A B (@nil Sym) (@nil Sym) [0;1;1;1] [0;0;1;1] [1;0;0;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_702_24 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD1RA_1LB0RF_0LB0RF_1RD0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD1LA_1RB0LF_0RB0LF_1LD0LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E B [0] [0] [0;1] [0;1] 5000%N. Qed.
