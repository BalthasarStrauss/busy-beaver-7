(* BEC7_1311.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1311) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1311_00 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1RF0LE_0LD1LC_0LB0RG_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_1LF0RE_0RD1RC_0RB0LG_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1311_01 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0RB_1LE1RA_1LF0LE_0RB1LD_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1LD0LB_1RE1LA_1RF0RE_0LB1RD_1RB0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A E E (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1311_02 : ~halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_1RE1RF_1RB0RB_1LD0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LC_1LD1RA_1LE1LF_1LB0LB_1RD0LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1311_03 : ~halts (TM_from_str "1RB0LA_0LC1LC_0RD1RC_1LE1RF_1LA0RA_---1RG_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1RC_0LD1LC_1RE1LF_1RA0LA_---1LG_0RG0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1311_04 : ~halts (TM_from_str "1RB0LA_0RC1LD_1LA1RC_0RF0LE_0RG0LD_1RD1RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RD_1RA1LC_0LF0RE_0LG0RD_1LD1LG_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1311_05 : ~halts (TM_from_str "1RB0LA_0RC1LG_1LD1RE_1LA0RA_---1RF_1RG0RD_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RG_1RD1LE_1RA0LA_---1LF_1LG0LD_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1311_06 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LD1RE_1RE1LA_1LD1RF_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RD1LE_1LE1RA_1RD1LF_1RB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1311_07 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LD1RF_1RE---_1LE1LA_---1RG_0RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RD1LF_1LE---_1RE1RA_---1LG_0LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1311_08 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0LC_1LA1RE_1RB0RF_1RD0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0RC_1RA1LE_1LB0LF_1LD0LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1311_09 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0LE_1LA1RB_0RF1RE_1RG0RA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0RE_1RA1LB_0LF1LE_1LG0LA_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1311_10 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0LE_0RG1RF_1RB0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0RE_0LG1LF_1LB0LD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1311_11 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA0LC_1RB1RF_1RB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA0RC_1LB1LF_1LB0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1311_12 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RB_1RB1RF_0LC0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA1LB_1LB1LF_0RC0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1311_13 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RD_1RB0RF_1RG1LB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LD_1LB0LF_1LG1RB_1RF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1311_14 : ~halts (TM_from_str "1RB0LA_1LB1LC_0RD0LF_1RE1RD_1LF0RG_---1LA_0RD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB1RC_0LD0RF_1LE1LD_1RF0LG_---1RA_0LD1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1311_15 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RE0LD_0LC0RC_0RF1LA_1RG---_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LE0RD_0RC0LC_0LF1RA_1LG---_1RA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_1311_16 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0RD_1RF0LB_1RG1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE0LD_1LF0RB_1LG1LE_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1311_17 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1LF0LG_1RB1RF_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1RF0RG_1LB1LF_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1311_18 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1RF0RC_1RB1RG_1RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1LF0LC_1LB1LG_1LF0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1311_19 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1RF0RC_1RG1LB_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1LF0LC_1LG1RB_1RA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1311_20 : ~halts (TM_from_str "1RB0LA_1LC1RB_1LD0LC_0RE0RA_1RG1RF_0RG---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LB_1RD0RC_0LE0LA_1LG1LF_0LG---_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1311_21 : ~halts (TM_from_str "1RB0LB_0LC1LB_1LG0RD_1RE1LD_0RF0RE_1LA1RF_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1311_22 : ~halts (TM_from_str "1RB0LB_0LC1LB_1LG1LD_0LE---_0RF0RE_1LA1RF_1RE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1311_23 : ~halts (TM_from_str "1RB0LB_0LC1LE_1LD1RC_---1LA_1LF1LE_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1311_24 : ~halts (TM_from_str "1RB0LB_1LC1LB_1RE0LD_0LC1LG_0RE0RF_1LA1RF_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.
