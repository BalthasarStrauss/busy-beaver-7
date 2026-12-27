(* BEC7_322.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 322) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_322_00 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1RE0LG_1LF1RE_1LA1LD_0LE1LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_322_01 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_0LD1LE_0LF0RB_1LA0LG_1LF1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_322_02 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RA_0RF1LE_1LD0LE_1LA0RC_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_0RD0LA_0LF1RE_1RD0RE_1RA0LC_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_322_03 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0LF0LE_0LD1LC_0RA1LC_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0RF0RE_0RD1RC_0LA1RC_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_322_04 : ~halts (TM_from_str "1RB0LA_0LC1RC_0RD1RC_1LE1RF_1LA0RA_---1RG_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LC_0LD1LC_1RE1LF_1RA0LA_---1LG_1LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_322_05 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1LE_1LA1LG_0RF1RG_0LD0RD_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1RD1RE_1RA1RG_0LF1LG_0RD0LD_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_322_06 : ~halts (TM_from_str "1RB0LA_0RC0RE_1LD1RB_0LE---_1RF1LA_1RD1RG_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LE_1RD1LB_0RE---_1LF1RA_1LD1LG_1LF0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_322_07 : ~halts (TM_from_str "1RB0LA_0RC1LG_1LD1RE_1LA0RA_---1RF_1LB0RD_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RG_1RD1LE_1RA0LA_---1LF_1RB0LD_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_322_08 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LD1RD_1RE1RF_1LE1LA_0RD0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RD1LD_1LE1LF_1RE1RA_0LD0LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_322_09 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RE_1LA0RA_1RF1LE_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LE_1RA0LA_1LF1RE_---1LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_322_10 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0LF_---0RD_1RF0LG_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0RF_---0LD_1LF0RG_0LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_322_11 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_---1RF_1RB0LG_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_---1LF_1LB0RG_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_322_12 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RG_1LB1RF_0LC0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LG_1RB1LF_0RC0LD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_322_13 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_0RD1RF_1RB0LC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_0LD1LF_1LB0RC_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_322_14 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RG_---1RF_0LB0RD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LG_---1LF_0RB0LD_1LB0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_322_15 : ~halts (TM_from_str "1RB0LA_1LB1LC_0RD0LF_1RE1RD_1LF0RG_---1LA_0RG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB1RC_0LD0RF_1LE1LD_1RF0LG_---1RA_0LG1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_322_16 : ~halts (TM_from_str "1RB0LA_1LC1LD_---1LA_1RG1RE_---0RF_0RG1RD_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RD_---1RA_1LG1LE_---0LF_0LG1LD_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_322_17 : ~halts (TM_from_str "1RB0LA_1LC1RE_0RD0LC_1LA1RD_0RF0RB_1RG---_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_0LD0RC_1RA1LD_0LF0LB_1LG---_1LF0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_322_18 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LE1LD_0LB1LC_1RA1LF_---1LG_1RC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_322_19 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD1RC_0RB0LD_1LC0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LE_1RD1LC_0LB0RD_1RC0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_322_20 : ~halts (TM_from_str "1RB0LC_0LC---_1RF0RD_1RE0LC_1RC0RA_1LG1RF_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC---_1LF0LD_1LE0RC_1LC0LA_1RG1LF_1RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_322_21 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0LD_1RE0LG_1LA1LE_1LA0RF_---1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_322_22 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LC_1LE0RA_1LB0LF_1RG1LF_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_322_23 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RB1LC_1LG1LE_1RF0LE_0RF0LC_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_322_24 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RG_1LA1LE_0LE1LA_0RB0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_0RD0LG_1RA1RE_0RE1RA_0LB0RF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;0] [0;0] 5000%N. Qed.
