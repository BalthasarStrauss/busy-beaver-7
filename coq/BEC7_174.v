(* BEC7_174.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 174) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_174_00 : ~halts (TM_from_str "1RB0RE_1RC1RD_1LD0RB_1RE1RD_1LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LD_1RD0LB_1LE1LD_1RF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_174_01 : ~halts (TM_from_str "1RB0RF_0LC1RC_0RD0LB_1LE0RA_1LC0RG_1RG---_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1LC_0LD0RB_1RE0LA_1RC0LG_1LG---_1LE1RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_174_02 : ~halts (TM_from_str "1RB0RF_0RC1LC_0RD1RE_1LE---_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RC_0LD1LE_1RE---_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_174_03 : ~halts (TM_from_str "1RB0RF_0RC1LE_0RD1RC_1LE---_1LA1LC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RE_0LD1LC_1RE---_1RA1RC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_174_04 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1RE---_0LE1RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1LE---_0RE1LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_174_05 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC0LD_1RE1LD_1RF1RG_1RB1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC0RD_1LE1RD_1LF1LG_1LB1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_174_06 : ~halts (TM_from_str "1RB0RF_1LC1LA_1LD1RC_0LE0LD_0RF1RB_1RG1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_1RD1LC_0RE0RD_0LF1LB_1LG1LA_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_174_07 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_1LB1LE_1RB---_0RC0RG_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LD0RC_1RB1RE_1LB---_0LC0LG_1RE0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_174_08 : ~halts (TM_from_str "1RB0RF_1LC1RB_0LD0LC_0RE1RG_1RF1RA_1LD---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0RD0RC_0LE1LG_1LF1LA_1RD---_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_174_09 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RE1RF_0RA1RE_1RA0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LE1LF_0LA1LE_1LA0RG_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_174_10 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_0RB0LD_0RF0LE_1RG1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_0LF0RE_1LG1LB_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_174_11 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD0RE_0RE---_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RA_0LD0LE_0LE---_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_174_12 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD0RB_0RA0LE_0LD1LC_0RG1RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD0LB_0LA0RE_0RD1RC_0LG1LD_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_174_13 : ~halts (TM_from_str "1RB0RF_1RC1RF_1RD0RG_1LE1RD_1LA0LE_0RA0LD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LF_1LD0LG_1RE1LD_1RA0RE_0LA0RD_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_174_14 : ~halts (TM_from_str "1RB0RG_0LB1LC_1LD1RC_0RE0LD_0LC1RF_0RA0RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1RD1LC_0LE0RD_0RC1LF_0LA0LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_174_15 : ~halts (TM_from_str "1RB0RG_0RC0LB_1RD---_1LE0RA_1RF0LE_1LB1RF_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RB_1LD---_1RE0LA_1LF0RE_1RB1LF_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_174_16 : ~halts (TM_from_str "1RB0RG_0RC0RB_1RD0RA_1LE1RD_0LF0LE_1LB1LD_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LB_1LD0LA_1RE1LD_0RF0RE_1RB1RD_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_174_17 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD1RF_1LE0LF_1RB0LE_1RA1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LD_1RD1LF_1RE0RF_1LB0RE_1LA1LA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_174_18 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RD_1LE1RA_1RF0LE_0LB0LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LD_1RE1LA_1LF0RE_0RB0RD_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_174_19 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RF_1LE0LF_0LF0LE_0RA0LC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LF_1RE0RF_0RF0RE_0LA0RC_---0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E F [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_174_20 : ~halts (TM_from_str "1RB0RG_0RC1RD_0LC1LA_0RE1RG_1RF---_0LD1RE_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LD_0RC1RA_0LE1LG_1LF---_0RD1LE_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_174_21 : ~halts (TM_from_str "1RB0RG_0RC1RD_1RD0LF_0LE1RG_1LC1LF_1RC1LE_---0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_174_22 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LD1RC_0RE0LD_0LC1RF_0RA0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1RD1LC_0LE0RD_0RC1LF_0LA0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_174_23 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_0LB1RE_1LD1RF_0LA0RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_0RB1LE_1RD1LF_0RA0LC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_174_24 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_0LB1LE_1RD0RF_0RA1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_0RB1RE_1LD0LF_0LA1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.
