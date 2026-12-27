(* BEC7_895.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 895) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_895_00 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD1LG_1LE1LB_1RA0LD_0RA1RE_---1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_895_01 : ~halts (TM_from_str "1RB0RF_1RC1RE_1RD0RB_0LB---_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LE_1LD0LB_0RB---_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_895_02 : ~halts (TM_from_str "1RB0RG_0LB1LC_1LD1RC_0RE0LD_0LC1RF_0RA1LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1RD1LC_0LE0RD_0RC1LF_0LA1RD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_895_03 : ~halts (TM_from_str "1RB0RG_0LC---_1RF0RD_1LE1RD_0LC0LE_1RA1RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1LF0LD_1RE1LD_0RC0RE_1LA1LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_895_04 : ~halts (TM_from_str "1RB0RG_0LC1LE_1LD1RC_0RB0LD_0RE1RF_0RA1RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RE_1RD1LC_0LB0RD_0LE1LF_0LA1LC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_895_05 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1RA_1LB1RC_1LF0LE_1LF0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD1LA_1RB1LC_1RF0RE_1RF0RA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E A [0;1] [0;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_895_06 : ~halts (TM_from_str "1RB0RG_0RC0RB_1RD0RA_1LE1RD_0LF0LE_1LB1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LB_1LD0LA_1RE1LD_0RF0RE_1RB1RD_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_895_07 : ~halts (TM_from_str "1RB0RG_1LC---_0RD1RC_1LE0RA_1LF0LB_0LB0LF_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0LD1LC_1RE0LA_1RF0RB_0RB0RF_0RF0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_895_08 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LC0LD_1RE0LF_0RE1RA_1LD0RD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LB_0RC0RD_1LE0RF_0LE1LA_1RD0LD_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_895_09 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_0LE1RF_1LC1RF_1LE0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_0RE1LF_1RC1LF_1RE0LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_895_10 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_1LE1RF_1LC1RE_---0RA_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_1RE1LF_1RC1LE_---0LA_1LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_895_11 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RE1LE_0RF1RF_0RA0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LE1RE_0LF1LF_0LA0RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_895_12 : ~halts (TM_from_str "1RB0RG_1LC1RD_1LA0LC_0RE1LD_0LF1RE_---0RB_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LD_1RA0RC_0LE1RD_0RF1LE_---0LB_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_895_13 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RB0LD_1LE0LC_1LB1LC_1RB0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_1LB0RD_1RE0RC_1RB1RC_1LB0LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_895_14 : ~halts (TM_from_str "1RB0RG_1RC---_1LC1LD_1LF1LE_1LF0LB_1RA0LD_0RA1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_895_15 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1RB_0LE1LA_0RG1LF_1LE0LF_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD1LB_0RE1RA_0LG1RF_1RE0RF_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_895_16 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LB---_1LE1RD_0LF0LE_1RA1LF_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LD_1RB---_1RE1LD_0RF0RE_1LA1RF_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_895_17 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0RB_1RB0LE_0LD1LC_0LA1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0LB_1LB0RE_0RD1RC_0RA1LA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_895_18 : ~halts (TM_from_str "1RB0RG_1RC1RG_1LD1RC_0RE0LD_0LC1RF_0RA---_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LG_1RD1LC_0LE0RD_0RC1LF_0LA---_1LA1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_895_19 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0RD_1RE1RD_1LF---_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD0LD_1LE1LD_1RF---_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_895_20 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0RE_0LE---_0RF1RE_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD0LE_0RE---_0LF1LE_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_895_21 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RE1LF_1LF0LG_1LG0LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_895_22 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RE1LF_1LF0LG_1RA0LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_895_23 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1LF0LG_1RA0RC_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_895_24 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0RE---_0LF1LE_1LG0LD_1RA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.
