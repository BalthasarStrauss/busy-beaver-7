(* BEC7_1020.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1020) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_1020_00 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RD_1RG0LE_1LD0LF_1RA1LE_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_1RD0LD_1LG0RE_1RD0RF_1LA1RE_1LB0LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B E (@nil Sym) (@nil Sym) [0;1;1;0] [0;1;0;0] [1;1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_1020_01 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RG_0LE0RG_1LF0LE_1LC1LE_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LG_0RE0LG_1RF0RE_1RC1RE_1LA1LC")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A E (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1020_02 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0LF0LE_0LD0RF_1RB1LC_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0RF0RE_0RD0LF_1LB1RC_0LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1020_03 : ~halts (TM_from_str "1RB0LA_0LC0RC_1LD1LA_0RE1RG_1RB1RF_1RE1RC_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LC_1RD1RA_0LE1LG_1LB1LF_1LE1LC_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1020_04 : ~halts (TM_from_str "1RB0LA_0LC1RC_0RD1RC_1LE1RF_1LA0RA_---1RG_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LC_0LD1LC_1RE1LF_1RA0LA_---1LG_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1020_05 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RD_1LA1RE_1RF0RE_0RG1RG_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1RD1LD_1RA1LE_1LF0LE_0LG1LG_0RD1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1020_06 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1LE_1LA1RF_0RD0RA_---1RG_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1RE_1RA1LF_0LD0LA_---1LG_1RB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1020_07 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_---0LF_1RG1RF_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_---0RF_1LG1LF_0RG0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1020_08 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1LE_0RG1RF_0LD0RD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1RE_0LG1LF_0RD0LD_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1020_09 : ~halts (TM_from_str "1RB0LA_0RC1RC_1LD1RE_1LA1RD_---0RF_1RG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LC_1RD1LE_1RA1LD_---0LF_1LG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1020_10 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA---_1RB0RF_1RG0RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA---_1LB0LF_1LG0LE_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1020_11 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD0RE_1LA---_1LF---_1RB0RG_1RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_0RD0LE_1RA---_1RF---_1LB0LG_1LE1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1020_12 : ~halts (TM_from_str "1RB0LA_1LB1LC_0RD0LF_1RE1RD_1LF0RG_---1LA_0RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB1RC_0LD0RF_1LE1LD_1RF0LG_---1RA_0LB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1020_13 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LE1LA_1RG0RB_1RF---_0LC0RG_1RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1RE1RA_1LG0LB_1LF---_0RC0LG_1LF1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1020_14 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LF0LD_1LA1RF_1LC---_1RD0RG_0RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_0RF0RD_1RA1LF_1RC---_1LD0LG_0LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1020_15 : ~halts (TM_from_str "1RB0LA_1RC1RG_0LD1LE_0RF1LA_1LC0RE_1RB---_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_0RD1RE_0LF1RA_1RC0LE_1LB---_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_1020_16 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RG_1LE0RB_0RA1LF_0LE1RA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LD_1RD1LG_1RE0LB_0LA1RF_0RE1LA_---0RF")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat D E (@nil Sym) (@nil Sym) [0;1] [1;1] [1;0] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1020_17 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LD1LC_1RA0LE_1LF0RE_1LG---_1LC1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1020_18 : ~halts (TM_from_str "1RB0LB_1RC0LB_1RD0RC_1LE1RF_0LA1LF_0LG1LE_1LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1020_19 : ~halts (TM_from_str "1RB0LB_1RC1LF_0RD0RG_1RE1RB_1LF1RE_0LA0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RF_0LD0LG_1LE1LB_1RF1LE_0RA0RF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1020_20 : ~halts (TM_from_str "1RB0LC_0RC0LF_0RD1RA_1RE0LG_1LB1RD_1LE0LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RF_0LD1LA_1LE0RG_1RB1LD_1RE0RB_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1020_21 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD1RF_1LE---_1RB0LE_0RG1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD1LF_1RE---_1LB0RE_0LG1LA_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1020_22 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD1RF_1LE---_1RB0LE_0RG1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD1LF_1RE---_1LB0RE_0LG1LA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1020_23 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LC_1LE0RA_1LB1LF_1RG0LF_0RG0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1020_24 : ~halts (TM_from_str "1RB0LC_1LC1RA_---1LD_1RD1RE_0RA0RF_1LG0RF_0LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LA_---1RD_1LD1LE_0LA0LF_1RG0LF_0RG1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
