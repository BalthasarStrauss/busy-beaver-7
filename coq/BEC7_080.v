(* BEC7_080.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 80) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_080_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC1LG_1LB1RF_1RC1RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC1RG_1RB1LF_1LC1LC_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_080_01 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF1LD_0LE---_1RE1LF_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_080_02 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF1LD_1LE1RB_1RD---_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_080_03 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LE1LF_1RA1LC_1RA0LG_0LE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_080_04 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG1LD_0LE0LB_1LF0LD_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_080_05 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LE1LD_0LB0LG_1LF---_1RA1LF_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_080_06 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE0LD_1LB---_1RB1LD_0LG1LA_0LB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_080_07 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LD0LC_0RE0LE_---0LF_1RF0RA_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_1RD0RC_0LE0RE_---0RF_1LF0LA_1LB1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=11 *)
Lemma bec7_080_08 : ~halts (TM_from_str "1RB0RA_1RC0LD_0LB0RF_1LE1LD_1RF0LG_---1RA_1LB1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat D A B [0] [1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_080_09 : ~halts (TM_from_str "1RB0RA_1RC0LD_1RD---_1RE1RD_1LF0RA_0RD1LG_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RD_1LD---_1LE1LD_1RF0LA_0LD1RG_1RF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_080_10 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD0LG_0LF1LE_---0LC_1RA1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_080_11 : ~halts (TM_from_str "1RB0RB_1LC0RA_0LD0LC_1LE0LG_1LF0LG_1RB1LE_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_080_12 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD0LC_1RE0RG_0RF---_0RD1RA_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD0RC_1LE0LG_0LF---_0LD1LA_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_080_13 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD0RA_0RE1LD_1RF0LG_1RC0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD0LA_0LE1RD_1LF0RG_1LC0LG_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_080_14 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1LA0LE_0RG1RF_0RE0LE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1RA0RE_0LG1LF_0LE0RE_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=0001 *)
Lemma bec7_080_15 : ~halts (TM_from_str "1RB0RB_1RC1LE_1RD0RA_1LE1RA_1LC0LF_---0LG_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RE_1LD0LA_1RE1LA_1RC0RF_---0RG_1RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A G G (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_080_16 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD0RG_0RA0LE_0LD1LC_1RG---_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD0LG_0LA0RE_0RD1RC_1LG---_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_080_17 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1RC_1LE0RD_0LE0LF_1RG1LF_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_1LD1LC_1RE0LD_0RE0RF_1LG1RF_0RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_080_18 : ~halts (TM_from_str "1RB0RC_1LA1RF_1LD1RC_0LE0LD_1LA1LB_0RA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LF_1RD1LC_0RE0RD_1RA1RB_0LA0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_080_19 : ~halts (TM_from_str "1RB0RC_1LC0LG_0RE0LD_1LC0LC_1LB1RF_1RA0RB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0RG_0LE0RD_1RC0RC_1RB1LF_1LA0LB_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_080_20 : ~halts (TM_from_str "1RB0RC_1LC0RB_0LC0LD_1RE1LD_0LE1RF_1RA0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LB_0RC0RD_1LE1RD_0RE1LF_1LA0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_080_21 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LD1LD_0RE0LC_1LD1RA_1RD1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC0LF_0RD1RD_0LE0RC_1RD1LA_1LD1LG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_080_22 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1RA_1LE1RG_1LF1RE_0RD0LF_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC---_1LD1LA_1RE1LG_1RF1LE_0LD0RF_1RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_080_23 : ~halts (TM_from_str "1RB0RD_0RC0RF_1RD1RG_1LE1RD_1LA0LE_0LA1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LF_1LD1LG_1RE1LD_1RA0RE_0RA1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_080_24 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD1RC_0RB0LD_1RC0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD1LC_0LB0RD_1LC0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
