(* BEC7_113.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 113) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_113_00 : ~halts (TM_from_str "1RB---_1RC1LG_1RD1LF_1RE1LD_0LC0RE_---0LG_1LA0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_113_01 : ~halts (TM_from_str "1RB---_1RC1RD_1LD1RB_1LE0LE_0RF0LD_0RG1RA_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1RD1LB_1RE0RE_0LF0RD_0LG1LA_1LF1LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_113_02 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_0LF0LE_0LG1LC_1RC1RA_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_0RF0RE_0RG1RC_1LC1LA_0LA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_113_03 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1RB0LE_0LD0RF_0LG1RA_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1LB0RE_0RD0LF_0RG1LA_1RC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_113_04 : ~halts (TM_from_str "1RB---_1RC1RG_1LC1RD_0RG0LE_0RA1LF_0LE0LF_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RC1LD_0LG0RE_0LA1RF_0RE0RF_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B F E [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_113_05 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0RB_1LE1RA_1LF0LE_0RB1LD_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1LD0LB_1RE1LA_1RF0RE_0LB1RD_0LC0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A E E (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_113_06 : ~halts (TM_from_str "1RB0LA_0LB1LC_1RD0RE_1LF1RE_0RC0LG_1LA1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1RC_1LD0LE_1RF1LE_0LC0RG_1RA1LF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_113_07 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RG1LD_1LA0RB_1RG1RF_0RD---_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1LG1RD_1RA0LB_1LG1LF_0LD---_1RA1LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_113_08 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RG1LD_1RD0RE_1LA1RE_1LC1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1LG1RD_1LD0LE_1RA1LE_1RC1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_113_09 : ~halts (TM_from_str "1RB0LA_0LC1RD_1RB1LC_0RE0RG_1RF0RA_1LA1RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LD_1LB1RC_0LE0LG_1LF0LA_1RA1LF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_113_10 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RG_1LE1RD_0LF0LE_0RA1RD_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1LD0LG_1RE1LD_0RF0RE_0LA1LD_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_113_11 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1LE_1LE0LG_0RB0LD_1LA1RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1RE_1RE0RG_0LB0RD_1RA1LF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_113_12 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RB_0LE---_0LB1LA_1RG1RE_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LB_0RE---_0RB1RA_1LG1LE_1LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_113_13 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD0RF_1LE1RE_0RC0LD_1LA1RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD0LF_1RE1LE_0LC0RD_1RA1LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_113_14 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RE_1LA0LE_1RF1LE_0RG0RD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LE_1RA0RE_1LF1RE_0LG0LD_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_113_15 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RE_1LA0LF_---1LF_1RG0RA_0RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LE_1RA0RF_---1RF_1LG0LA_0LF0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_113_16 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_0LF0RG_1RA0RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_0RF0LG_1LA0LE_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_113_17 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0LF_0RF0RD_1RE0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0RF_0LF0LD_1LE0LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_113_18 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_---1RF_0LG0RD_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_---1LF_0RG0LD_0LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_113_19 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1LB_1RB1RF_1LD0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1RB_1LB1LF_1RD0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_113_20 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1RB_1LA0RG_1LF0RD_0RC1RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_1RD1LB_1RA0LG_1RF0LD_0LC1LF_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_113_21 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD1RB_1LA0RG_1RF0RD_0RC1RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_1RD1LB_1RA0LG_1LF0LD_0LC1LF_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_113_22 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LE0LD_1LA---_1RG0RF_0RG1RC_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LB_0RE0RD_1RA---_1LG0LF_0LG1LC_1RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_113_23 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1RF0LG_1RB1RF_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1LF0RG_1LB1LF_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_113_24 : ~halts (TM_from_str "1RB0LA_1LC0RG_0LD0LC_0RE0RG_1RD1RF_1LD---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LG_0RD0RC_0LE0LG_1LD1LF_1RD---_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
