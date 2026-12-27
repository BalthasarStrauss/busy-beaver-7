(* BEC7_929.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 929) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_929_00 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_1LE1RD_1LF0LE_0RC1RG_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_1RE1LD_1RF0RE_0LC1LG_0LB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_929_01 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LE_0RE0LD_1RF1RA_1LG1RG_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RE_0LE0RD_1LF1LA_1RG1LG_1LE0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_929_02 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RC_1LE0LD_1RB0RG_1RE1RF_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LC_1RE0RD_1LB0LG_1LE1LF_0LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_929_03 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1RB_0LE0RB_1RF0LE_0LG0LB_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0LD1LB_0RE0LB_1LF0RE_0RG0RB_1LA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_929_04 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1RG_1LE0RD_0LE0LF_1LA1LB_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0LD1LG_1RE0LD_0RE0RF_1RA1RB_1LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_929_05 : ~halts (TM_from_str "1RB---_1RC1LE_1LD1LC_1RE0LC_1LG0RF_0RE1RD_1LA1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_929_06 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0LF0LE_0LD1LC_0RA1LC_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0RF0RE_0RD1RC_0LA1RC_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_929_07 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0RF0LE_0LD1LC_0RA0LB_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0LF0RE_0RD1RC_0LA0RB_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_929_08 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1RF0LE_0LD1LC_---1RG_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_1LF0RE_0RD1RC_---1LG_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_929_09 : ~halts (TM_from_str "1RB0LA_0LB1LC_0LD0RE_1LA1RD_0RC0RF_1RG---_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1RC_0RD0LE_1RA1LD_0LC0LF_1LG---_1LD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_929_10 : ~halts (TM_from_str "1RB0LA_0LB1LC_1RD0RE_1RF1RE_0RC0LG_1LG---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1RC_1LD0LE_1LF1LE_0LC0RG_1RG---_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_929_11 : ~halts (TM_from_str "1RB0LA_0LC0RG_0RD1RC_1LE1RE_1LA1RF_1LC0RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LG_0LD1LC_1RE1LE_1RA1LF_1RC0LB_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_929_12 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RB_0LE0RE_---1LA_1RG1LD_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LB_0RE0LE_---1RA_1LG1RD_1LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_929_13 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD0RD_1LE---_0RB0LF_0LD0RE_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD0LD_1RE---_0LB0RF_0RD0LE_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_929_14 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1LC_---1RF_1LB0RG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1RC_---1LF_1RB0LG_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_929_15 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RG_---0RF_1LC0RG_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LG_---0LF_1RC0LG_1LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_929_16 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RD_1LA1RE_1RB0LB_0RG0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LD_1RA1LE_1LB0RB_0LG0RD_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_929_17 : ~halts (TM_from_str "1RB0LA_1LC---_1RF1LD_1RE0LE_1RB0RC_1LG1RD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_1LF1RD_1LE0RE_1LB0LC_1RG1LD_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_929_18 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0LB_1RF0RG_1LA1RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE0RB_1LF0LG_1RA1LF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_929_19 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0RG_1RF1RD_0LC0RE_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE0LG_1LF1LD_0RC0LE_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_929_20 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RG1RE_1RF0RC_0LF1RG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LG1LE_1LF0LC_0RF1LG_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_929_21 : ~halts (TM_from_str "1RB0LA_1LC1LD_0RD1LA_1LG0RE_---1RF_1RD1RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RD_0LD1RA_1RG0LE_---1LF_1LD1LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_929_22 : ~halts (TM_from_str "1RB0LA_1LC1RF_0RD1RC_1LE1RF_1LA---_1LA0RG_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LF_0LD1LC_1RE1LF_1RA---_1RA0LG_0LF0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=10 *)
Lemma bec7_929_23 : ~halts (TM_from_str "1RB0LA_1RC1LE_0RD---_1LA1RF_1LA0LB_1RD0RG_1LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1RE_0LD---_1RA1LF_1RA0RB_1LD0LG_1RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_929_24 : ~halts (TM_from_str "1RB0LB_0LC1LB_0LE1LD_1LA---_1RF0LE_0RF0RG_1LD1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
