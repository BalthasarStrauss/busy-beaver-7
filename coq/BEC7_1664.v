(* BEC7_1664.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1664) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1664_00 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_1LE1RD_1LF0LE_0RC0LE_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_1RE1LD_1RF0RE_0LC0RE_0LB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=11 *)
Lemma bec7_1664_01 : ~halts (TM_from_str "1RB---_1RC0RB_0LD1LC_1RA1LE_1LG0LF_0RB0LB_0LC1LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1664_02 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RE_0LB1LC_1RA1RF_0LG0LE_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1664_03 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1RG_1LE0LG_1LF1RA_0RD0LF_0RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_0LD1LG_1RE0RG_1RF1LA_0LD0RF_0LB1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1664_04 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_1RG1LE_1LA0LF_0RD0LG_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1664_05 : ~halts (TM_from_str "1RB---_1RC1LD_0RD0RC_1LE0LG_0LF1LA_1RD1LF_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1664_06 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1RC_0RE0LD_0LF1RF_0RG0RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD1LC_0LE0RD_0RF1LF_0LG0LA_0RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1664_07 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RC_0RE0LD_0LF1RF_0RG0RA_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LE_1RD1LC_0LE0RD_0RF1LF_0LG0LA_0RC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1664_08 : ~halts (TM_from_str "1RB---_1RC1RE_1RD1RB_1LE1RA_1RG0LF_0LE1LE_0RG1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1664_09 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0RF0LE_0LD1LC_0RE1LB_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0LF0RE_0RD1RC_0LE1RB_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1664_10 : ~halts (TM_from_str "1RB0LA_0LB1LC_1RD0RE_1RF1RE_0RC0LG_1LA1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1RC_1LD0LE_1LF1LE_0LC0RG_1RA1LF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1664_11 : ~halts (TM_from_str "1RB0LA_0LC---_0RF0LD_0RE1RG_1RC1RF_1LD0RB_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_0LF0RD_0LE1LG_1LC1LF_1RD0LB_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1664_12 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RD1LC_---1RE_1LB0RB_1RG1LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1LD1RC_---1LE_1RB0LB_1LG1RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=00 d1=1 *)
Lemma bec7_1664_13 : ~halts (TM_from_str "1RB0LA_0LC1RD_1RA1LB_0RA0LE_---1LF_1RG0LF_0RG0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1664_14 : ~halts (TM_from_str "1RB0LA_0RC---_1RD1RC_1LE0RD_0LE0LF_1RG1LF_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1LD1LC_1RE0LD_0RE0RF_1LG1RF_1RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1664_15 : ~halts (TM_from_str "1RB0LA_0RC1LF_1LD1RB_0LE---_1LA0RD_0RD1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RF_1RD1LB_0RE---_1RA0LD_0LD1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1664_16 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RE_0RA1RF_1LB1RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LE_0LA1LF_1RB1LG_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1664_17 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RG_0RD1RF_1RB0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LG_0LD1LF_1LB0RC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1664_18 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD1RC_1LA0RD_0LF0RF_1RG1RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD1LC_1RA0LD_0RF0LF_1LG1LA_1RD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1664_19 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD0LE_1LA---_1RF0RF_1LG1LD_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_0RD0RE_1RA---_1LF0LF_1RG1RD_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1664_20 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE1LE_1LF0RG_1LA1RF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE1RE_1RF0LG_1RA1LF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1664_21 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_1RF0RC_1RB1RF_1RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_1LF0LC_1LB1LF_1LE0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1664_22 : ~halts (TM_from_str "1RB0LA_1LC1LB_0RE1LD_1LA---_1RG0RF_0RE0RG_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RB_0LE1RD_1RA---_1LG0LF_0LE0LG_1RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1664_23 : ~halts (TM_from_str "1RB0LB_0RC---_1RD0RE_0LE0RD_0LA1LF_1RE1LG_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1664_24 : ~halts (TM_from_str "1RB0LB_1LC0LG_1RD1LB_0RE0RD_1LF1LC_0LE1RA_1LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
