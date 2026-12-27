(* BEC7_886.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 886) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_886_00 : ~halts (TM_from_str "1RB---_1RC1LE_0LD0LC_1RF0RE_1LC1RE_0RG0RA_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_0RD0RC_1LF0LE_1RC1LE_0LG0LA_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_886_01 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RC_1LD0LE_1LB1LF_0LA0LG_1RC1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_886_02 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1LC_0LB0RD_---0LF_0LA0LG_0RG1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_886_03 : ~halts (TM_from_str "1RB---_1RC1LG_0RD1LD_1LB0RE_0RA1RF_1RD1RE_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RG_0LD1RD_1RB0LE_0LA1LF_1LD1LE_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G E [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_886_04 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RA_1RE1RD_1LF0RC_0RD1LG_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LC_1RD0LA_1LE1LD_1RF0LC_0LD1RG_1RF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_886_05 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_0LG0LE_0LD0RA_0RC0RA_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_0RG0RE_0RD0LA_0LC0LA_1LB1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_886_06 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0RF0LE_0LD1LC_0LA1LB_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0LF0RE_0RD1RC_0RA1RB_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_886_07 : ~halts (TM_from_str "1RB0LA_0LB0RC_1LD1LE_1LA1RD_1RC0RF_---1RG_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB0LC_1RD1RE_1RA1LD_1LC0LF_---1LG_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_886_08 : ~halts (TM_from_str "1RB0LA_0LC0LD_0RG0RD_1LE0RF_1LA1RE_1RC1RD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RD_0LG0LD_1RE0LF_1RA1LE_1LC1LD_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_886_09 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RB1RD_1LE0LF_---1LA_0RC1RG_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1LB1LD_1RE0RF_---1RA_0LC1LG_1LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_886_10 : ~halts (TM_from_str "1RB0LA_0LC0RG_---1LD_1RE0LC_1RF0RF_1LA1RF_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LG_---1RD_1LE0RC_1LF0LF_1RA1LF_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_886_11 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RB_1LE1RC_0LF0LE_1RB0LG_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1LD0LB_1RE1LC_0RF0RE_1LB0RG_0LB0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_886_12 : ~halts (TM_from_str "1RB0LA_0RC0LE_1LD1RE_1LA0RA_---1RF_1LG0RD_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RE_1RD1LE_1RA0LA_---1LF_1RG0LD_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_886_13 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RE_1LA0RA_1RA1RF_1RB0RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LE_1RA0LA_1LA1LF_1LB0LD_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_886_14 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RE_1LA0RA_1RF0LC_1RB0RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LE_1RA0LA_1LF0RC_1LB0LD_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_886_15 : ~halts (TM_from_str "1RB0LA_0RC1LE_0RD1RG_1LA1RD_0RC1LF_0LE0RA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RE_0LD1LG_1RA1LD_0LC1RF_0RE0LA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_886_16 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RE_1LA0RA_1RF0LE_1RG---_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LE_1RA0LA_1LF0RE_1LG---_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_886_17 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1LE_1LA0RA_0RE1RF_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1RE_1RA0LA_0LE1LF_---1LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_886_18 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_1RB0RF_---1RG_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_1LB0LF_---1LG_0RG0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_886_19 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA---_---1RF_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA---_---1LF_1RB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_886_20 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA---_1LC1RF_1LB0RG_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA---_1RC1LF_1RB0LG_0LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_886_21 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_---1RF_0RG0RD_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_---1LF_0LG0LD_0RA1RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_886_22 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RF_0LG0RD_---1LE_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LF_0RG0LD_---1RE_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_886_23 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RF_1RG0RD_---1LA_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LF_1LG0LD_---1RA_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_886_24 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA0LC_0LE1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA0RC_0RE1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.
