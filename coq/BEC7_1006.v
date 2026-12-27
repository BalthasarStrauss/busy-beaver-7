(* BEC7_1006.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1006) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1006_00 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LD0RB_0RA0LE_0LD1LC_1RG1RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RD_1RD0LB_0LA0RE_0RD1RC_1LG1LD_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1006_01 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD0RB_0RA0LE_0LD1LC_0RB1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RG_1RD0LB_0LA0RE_0RD1RC_0LB1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1006_02 : ~halts (TM_from_str "1RB0RF_1RC0RF_0RD0RG_1LE---_0LA0LE_1LE1RF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LF_0LD0LG_1RE---_0RA0RE_1RE1LF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1006_03 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0RB_0RA0LE_0LD1LC_1LE1RD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD0LB_0LA0RE_0RD1RC_1RE1LD_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_1006_04 : ~halts (TM_from_str "1RB0RF_1RC1RA_0LD1RD_0RA1LE_0LD0LE_0RG---_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LA_0RD1LD_0LA1RE_0RD0RE_0LG---_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_1006_05 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD1RD_0RA1LE_0LF0LE_0RG1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LG_0RD1LD_0LA1RE_0RF0RE_0LG1LC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1006_06 : ~halts (TM_from_str "1RB0RG_0LC0LB_0RE1RD_1LB1RD_1RC0RF_1RA---_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RB_0LE1LD_1RB1LD_1LC0LF_1LA---_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1006_07 : ~halts (TM_from_str "1RB0RG_0LC1LC_1LE0LD_1LC1LB_1RF0LE_0RF0RA_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1006_08 : ~halts (TM_from_str "1RB0RG_0LC1LE_1LD1RC_0RB0LD_0RF1RC_0RA1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RE_1RD1LC_0LB0RD_0LF1LC_0LA1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1006_09 : ~halts (TM_from_str "1RB0RG_0RC1LA_1RD1RG_0RE---_1LF0RB_0LB0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RA_1LD1LG_0LE---_1RF0LB_0RB0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1006_10 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0RF_1LE1RA_1RB0LE_1RD1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD0LF_1RE1LA_1LB0RE_1LD1RF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1006_11 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RF_1LE1RB_1RB0LE_---1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LD_1RD1LF_1RE1LB_1LB0RE_---1LA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1006_12 : ~halts (TM_from_str "1RB0RG_1LC0LB_1RA0RD_0RA1LE_1LF---_1LC0LD_1RC0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1006_13 : ~halts (TM_from_str "1RB0RG_1LC0RC_1LD1RC_0RE0LD_1LC1RF_0LG0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LC_1RD1LC_0LE0RD_1RC1LF_0RG0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_1006_14 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_1LB0LE_0RF0RE_1LA---_1RE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_1RB0RE_0LF0LE_1RA---_1LE1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1006_15 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RD0LC_1LE1LF_1LB1LE_---0RB_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_1LD0RC_1RE1RF_1RB1RE_---0LB_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1006_16 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_0RE0LF_1LD1RF_0RA---_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_0LE0RF_1RD1LF_0LA---_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1006_17 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_0RE1RF_1LD1RE_1LC0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_0LE1LF_1RD1LE_1RC0LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1006_18 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_0LE1RF_1LC0RG_0RE1LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_0RE1LF_1RC0LG_0LE1RB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1006_19 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_1LB0RE_1RF0LE_0RA---_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_1RB0LE_1LF0RE_0LA---_1LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1006_20 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_1LE1RF_1RF1LC_0RA0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_1RE1LF_1LF1RC_0LA0RE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1006_21 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE1RF_---1RF_0RA0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE1LF_---1LF_0LA0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1006_22 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LF0LD_0RE1LE_0LC0RA_1RE1LC_---1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1006_23 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE1RD_0RA1RE_1LF1RE_0RC0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_0RE1LD_0LA1LE_1RF1LE_0LC0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1006_24 : ~halts (TM_from_str "1RB0RG_1LC1RG_0RD0LC_1LE0RF_1LB0RB_---1RA_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LG_0LD0RC_1RE0LF_1RB0LB_---1LA_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
