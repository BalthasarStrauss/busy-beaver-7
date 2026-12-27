(* BEC7_1881.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1881) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1881_00 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE1LB_0RA0RF_---1RG_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE1RB_0LA0LF_---1LG_0LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1881_01 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LD_0RE0LC_1LF1RG_1RA1RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RD_0LE0RC_1RF1LG_1LA1LC_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1881_02 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RE0LD_1RA0LC_1LA1RG_0RE0RE_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1LE0RD_1LA0RC_1RA1LG_0LE0LE_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1881_03 : ~halts (TM_from_str "1RB0RF_1LC1RB_0LD0LC_0RE0LG_1RD0RF_1RA---_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0RD0RC_0LE0RG_1LD0LF_1LA---_0LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1881_04 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_0LB1RE_0RA---_1RG---_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_0RB1LE_0LA---_1LG---_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1881_05 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RD1RE_0RA0LE_1RG---_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LD1LE_0LA0RE_1LG---_1RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1881_06 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RE0LG_0RA1RE_1RA---_1RG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LE0RG_0LA1LE_1LA---_1LG1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1881_07 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RE1LG_0RA1RE_1RA---_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LE1RG_0LA1LE_1LA---_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1881_08 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_1LE1LG_0RA1RA_1RA1RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_1RE1RG_0LA1LA_1LA1LE_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1881_09 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LE0LD_1LE1LG_1RF1LC_0LC0RA_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1881_10 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD1RC_0RE0LD_0LB1RA_0RA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_1RD1LC_0LE0RD_0RB1LA_0LA0LC_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1881_11 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0RC_0LD0LE_1RA1LE_1RC1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD0LC_0RD0RE_1LA1RE_1LC1LF_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1881_12 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD0LF_0RC1LE_1RB0LE_1RG0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD0RF_0LC1RE_1LB0RE_1LG0LD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1881_13 : ~halts (TM_from_str "1RB0RF_1RC1RC_0RD---_1LE1RD_1RD1LA_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LC_0LD---_1RE1LD_1LD1RA_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1881_14 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD1RF_1LE1RD_1LB0LE_0RA0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LF_1RD1LF_1RE1LD_1RB0RE_0LA0RG_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1881_15 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD1RG_1LE1RD_1LA0LE_0RA0LD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LF_1RD1LG_1RE1LD_1RA0RE_0LA0RD_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1881_16 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0RB_1RF0LE_0LD1LC_---1LA_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD0LB_1LF0RE_0RD1RC_---1RA_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1881_17 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0RC_0LD0LE_1RA1LE_1RC1RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD0LC_0RD0RE_1LA1RE_1LC1LF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1881_18 : ~halts (TM_from_str "1RB0RG_0LB1RC_1LD1RC_1LE0LD_0RF0LD_0RA1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1LC_1RD1LC_1RE0RD_0LF0RD_0LA1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1881_19 : ~halts (TM_from_str "1RB0RG_0LC0LB_0RE1RD_1LB1RD_1RC1RF_1LA---_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RB_0LE1LD_1RB1LD_1LC1LF_1RA---_1LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1881_20 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD1LB_1RE0RF_1LC0RA_0LB1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD1RB_1LE0LF_1RC0LA_0RB1LD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1881_21 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LA1RC_1RE---_0LF1RD_0LA0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LD_1RA1LC_1LE---_0RF1LD_0RA0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1881_22 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LA1RC_1RE---_0LF1RE_0LA0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LD_1RA1LC_1LE---_0RF1LE_0RA0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1881_23 : ~halts (TM_from_str "1RB0RG_1LC0LB_1LD1LB_0LE---_1RF0LE_0RF0RA_0LA1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1881_24 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_1LB1RE_1LA1LF_0RA1RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_1RB1LE_1RA1RF_0LA1LF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
