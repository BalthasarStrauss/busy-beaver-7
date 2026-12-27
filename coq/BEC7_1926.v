(* BEC7_1926.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1926) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1926_00 : ~halts (TM_from_str "1RB0RF_1LC---_0RD0LC_1LE1RA_1LC1RE_1RD0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LD0RC_1RE1LA_1RC1LE_1LD0LG_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1926_01 : ~halts (TM_from_str "1RB0RF_1LC---_1LF0RD_1LE1RD_0LC0LE_0RG0RD_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RF0LD_1RE1LD_0RC0RE_0LG0LD_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1926_02 : ~halts (TM_from_str "1RB0RF_1LC---_1LF1RD_1LE0RD_0LE0LC_0RG1RD_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RF1LD_1RE0LD_0RE0RC_0LG1LD_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1926_03 : ~halts (TM_from_str "1RB0RF_1LC0LD_0LE1LD_0LB---_1RF1LE_0RG0RF_0LA1RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1926_04 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC0LD_1LE1RC_1RA0RG_1RE---_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC0RD_1RE1LC_1LA0LG_1LE---_0LF0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1926_05 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LD0LC_0RD1RE_0RA0LE_1RA---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RG_1RD0RC_0LD1LE_0LA0RE_1LA---_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1926_06 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_1LB1RE_0RA1LF_---1RG_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LD0RC_1RB1LE_0LA1RF_---1LG_1LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1926_07 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_1LE0LF_1LB---_0RA0RG_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LD0RC_1RE0RF_1RB---_0LA0LG_1RE0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1926_08 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_---0RA_1RG1RA_1RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_---0LA_1LG1LA_1LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1926_09 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_0RG0RA_1LC1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_0LG0LA_1RC1LA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1926_10 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RD0LC_1LB1RD_1RB0RA_1LA1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_0LD0RC_1RB1LD_1LB0LA_1RA1LG_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1926_11 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_0RB0LD_0LD0RA_---1RG_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_0RD0LA_---1LG_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1926_12 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_1LA0LD_0RA0RB_0RG0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_1RA0RD_0LA0LB_0LG0RC_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1926_13 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RA_1LE0RD_0LE1LF_0LG1RA_0RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LA_1RE0LD_0RE1RF_0RG1LA_0LB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1926_14 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RC_0LD0LE_1RA1LE_1RC1RG_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LC_0RD0RE_1LA1RE_1LC1LG_0RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1926_15 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RC_0LE0LD_0RF0LC_0RG---_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LC_0RE0RD_0LF0RC_0LG---_1RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1926_16 : ~halts (TM_from_str "1RB0RF_1RC1LA_1RD0RD_1RE1RD_1LB---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RA_1LD0LD_1LE1LD_1RB---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1926_17 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD0RB_0RA0LE_0LD1LC_1LE1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD0LB_0LA0RE_0RD1RC_1RE1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1926_18 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD1LA_0RA1LE_1RC0LE_---1RG_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD1RA_0LA1RE_1LC0RE_---1LG_1LA1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1926_19 : ~halts (TM_from_str "1RB0RF_1RC1RE_1LD1RC_1LA0LD_0RA0LD_0RG0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LE_1RD1LC_1RA0RD_0LA0RD_0LG0RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1926_20 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD1RF_1LE0RA_1RB0LE_1LF0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LA_0RD1LF_1RE0LA_1LB0RE_1RF0RG_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1926_21 : ~halts (TM_from_str "1RB0RG_0RC1RF_0RD1RF_1LE0RD_0LE1LA_1RC0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_0LD1LF_1RE0LD_0RE1RA_1LC0LA_---0RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1926_22 : ~halts (TM_from_str "1RB0RG_1LC0LA_0LE1RD_0RA1RE_1LF1RE_0RC0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RA_0RE1LD_0LA1LE_1RF1LE_0LC0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1926_23 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_1RE1LF_0RF1RE_1RB0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RC_1LE1RF_0LF1LE_1LB0RD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1926_24 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_1RE1LD_1RF0RF_0RA1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_1LE1RD_1LF0LF_0LA1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
