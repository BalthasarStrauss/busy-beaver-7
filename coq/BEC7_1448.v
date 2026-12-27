(* BEC7_1448.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1448) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=1 *)
Lemma bec7_1448_00 : ~halts (TM_from_str "1RB---_1RC1RA_1RD1LE_1LC0LG_1LF0RE_0LF1LD_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_1LD1RE_1RC0RG_1RF0LE_0RF1RD_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1448_01 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RG_1RB0LE_0LD1LC_1RC1RA_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LG_1LB0RE_0RD1RC_1LC1LA_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1448_02 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0RF0LE_0LD1LC_1RB1LA_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0LF0RE_0RD1RC_1LB1RA_1LC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1448_03 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1RF0LE_0LD1LC_1RA0RB_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_1LF0RE_0RD1RC_1LA0LB_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1448_04 : ~halts (TM_from_str "1RB---_1RC1RG_1RD1RB_0LE0RD_0RC1LF_1LE0LF_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1LD1LB_0RE0LD_0LC1RF_1RE0RF_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1448_05 : ~halts (TM_from_str "1RB0LA_0LB0RC_1LD1RE_1LA1RD_1RF0RE_1RG0RC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB0LC_1RD1LE_1RA1LD_1LF0LE_1LG0LC_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1448_06 : ~halts (TM_from_str "1RB0LA_0LB1RC_0RD1RC_1LE1RE_1LA1RF_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1LC_0LD1LC_1RE1LE_1RA1LF_1RB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1448_07 : ~halts (TM_from_str "1RB0LA_0LC0RC_1LD1LA_0LE---_1LG0RF_1RE1RD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LC_1RD1RA_0RE---_1RG0LF_1LE1LD_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1448_08 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RE_1LA0RF_0RD1RF_1RG0LC_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1RD1LE_1RA0LF_0LD1LF_1LG0RC_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1448_09 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LD1RE_1LA0LE_1RA1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LD_1RD1LE_1RA0RE_1LA1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1448_10 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD0LC_1RE1LC_1RF0RE_1LA0RB_0LC---") c0.
Proof. solve_bec7_vm 1000%N 3%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1448_11 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RD_1LA1RE_1RB0RF_---0RA_1RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LD_1RA1LE_1LB0LF_---0LA_1LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1448_12 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LD1RF_0RE0RA_1LF---_1LA1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RD1LF_0LE0LA_1RF---_1RA1LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1448_13 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_1RB0RF_0RG1LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_1LB0LF_0LG1RF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1448_14 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_0RD1LE_1LA1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_0LD1RE_1RA1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1448_15 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RG_---1RF_0LD0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LG_---1LF_0RD0LG_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1448_16 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RF_0RD1LE_1LA0RA_---1RG_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LF_0LD1RE_1RA0LA_---1LG_1RB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1448_17 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA1RD_0RF---_0RG0RE_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_0RD1LE_1RA1LD_0LF---_0LG0LE_1RD0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1448_18 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RB_1RB0RF_1RG0RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LB_1LB0LF_1LG0LC_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1448_19 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA---_0RG1RF_1RB0LC_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA---_0LG1LF_1LB0RC_0LF0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1448_20 : ~halts (TM_from_str "1RB0LA_1LC0RB_1LD1LA_1RE1LE_1LG0RF_---1RD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LB_1RD1RA_1LE1RE_1RG0LF_---1LD_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1448_21 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0RF_1RF1RG_0LC0RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE0LF_1LF1LG_0RC0LD_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1448_22 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RG1LA_0LC1RE_1RF0RC_1RB1RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LG1RA_0RC1LE_1LF0LC_1LB1LF_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1448_23 : ~halts (TM_from_str "1RB0LA_1LC1RF_---1LD_1RE0LA_1LG0RB_1RE0RF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LF_---1RD_1LE0RA_1RG0LB_1LE0LF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_1448_24 : ~halts (TM_from_str "1RB0LA_1RC1LE_0RD---_1LA1RF_0LC0LB_1RD1RG_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1RE_0LD---_1RA1LF_0RC0RB_1LD1LG_1RB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.
