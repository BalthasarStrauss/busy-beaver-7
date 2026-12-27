(* BEC7_585.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 585) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_585_00 : ~halts (TM_from_str "1RB0RF_0RC1LE_0LC1RD_0LB0RA_1LB1RG_---1RA_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RE_0RC1LD_0RB0LA_1RB1LG_---1LA_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_585_01 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE0RB_1RB0LE_1LG0RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE0LB_1LB0RE_1RG0LG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_585_02 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE0RE_1RB0LE_1RG---_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE0LE_1LB0RE_1LG---_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_585_03 : ~halts (TM_from_str "1RB0RF_1LC---_0RD0LC_1LE1RA_1LC1RE_1RE0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LD0RC_1RE1LA_1RC1LE_1LE0LG_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_585_04 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RE0RD_1LB1RD_0LC1RF_1RG1RE_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_1LE0LD_1RB1LD_0RC1LF_1LG1LE_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=01 *)
Lemma bec7_585_05 : ~halts (TM_from_str "1RB0RF_1LC0LE_1LD0LC_0RE1LC_---1RF_1RG0LE_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_1RD0RC_0LE1RC_---1LF_1LG0RE_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_585_06 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RE0LD_0LC0LG_1LF1RB_1RA0RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_0LE0RD_0RC0RG_1RF1LB_1LA0LF_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_585_07 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC1LD_1RD1RE_1RA1LE_1LG1RF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC1RD_1LD1LE_1LA1RE_1RG1LF_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_585_08 : ~halts (TM_from_str "1RB0RF_1LC1LA_1LD1RC_0RE0LD_0LB1RA_0RA0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_1RD1LC_0LE0RD_0RB1LA_0LA0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=01 *)
Lemma bec7_585_09 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_0LB1RE_0RF---_1RA1LG_1RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LD0RC_0RB1LE_0LF---_1LA1RG_1LG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=01 *)
Lemma bec7_585_10 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_0LB1RE_1LB---_1RA1LG_1RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LD0RC_0RB1LE_1RB---_1LA1RG_1LG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_585_11 : ~halts (TM_from_str "1RB0RF_1LC1RB_0LD0LC_1RE1RB_1LE0RF_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0RD0RC_1LE1LB_1RE0LF_1LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_585_12 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_0LB1LE_1RA1RG_1RE0RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_0RB1RE_1LA1LG_1LE0LF_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_585_13 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RD1RE_1LF0LB_1RA1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LD1LE_1RF0RB_1LA1LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_585_14 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_1RE0LC_1RG0LF_1RA0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_1LE0RC_1LG0RF_1LA0LE_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_585_15 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_0RB0LD_0LA0RA_1LG1RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_0RA0LA_1RG1LA_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_585_16 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_0RB0LD_1LD0RA_---1RG_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_1RD0LA_---1LG_1RC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_585_17 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RC_1LE0LD_1RA1LE_0LG1RF_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD1LC_1RE0RD_1LA1RE_0RG1LF_1LG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_585_18 : ~halts (TM_from_str "1RB0RF_1RC1RE_0RD---_1LA1RD_0LA---_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LE_0LD---_1RA1LD_0RA---_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_585_19 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0RC_0LD0LE_1RA1LE_1RC1RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD0LC_0RD0RE_1LA1RE_1LC1LF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_585_20 : ~halts (TM_from_str "1RB0RG_0LC---_0LC0LD_1RE1RG_0RF1RA_1LD1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_0RC0RD_1LE1LG_0LF1LA_1RD1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_585_21 : ~halts (TM_from_str "1RB0RG_0LC0LE_1LE1RD_1RC---_1LF0LB_1RA0LG_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RE_1RE1LD_1LC---_1RF0RB_1LA0RG_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_585_22 : ~halts (TM_from_str "1RB0RG_0LC1LE_1LA1LD_1LB---_1RF1LE_0RA0RF_1LE0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_585_23 : ~halts (TM_from_str "1RB0RG_0LC1LE_1LA1LD_1LC---_1RF0LE_0RF0RA_1LE0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_585_24 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0LF_0LD1LE_1LB---_0RA1RA_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD0RF_0RD1RE_1RB---_0LA1LA_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D [0] [0] [1] [0] 5000%N. Qed.
