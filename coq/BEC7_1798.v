(* BEC7_1798.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1798) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=10 *)
Lemma bec7_1798_00 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1LE0LG_1LF0RE_1RA0RF_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_0LE1RD_1RE0RG_1RF0LE_1LA0LF_1RC0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D G [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1798_01 : ~halts (TM_from_str "1RB1RF_0LC0RF_0LC0LD_1RA1RE_1LC0RE_1LD1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LF_0RC0RD_1LA1LE_1RC0LE_1RD1LG_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1798_02 : ~halts (TM_from_str "1RB1RF_0LC0RF_1RA0RD_1LE1RD_0LC0LE_1LC0RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LF_1LA0LD_1RE1LD_0RC0RE_1RC0LG_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1798_03 : ~halts (TM_from_str "1RB1RF_0LC0RG_1LE1LD_1LC0LD_1LF1RB_1RA0RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LG_1RE1RD_1RC0RD_1RF1LB_1LA0LF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1798_04 : ~halts (TM_from_str "1RB1RF_0LC0RG_1RA0RD_1LE1RD_1LC0LE_0RB1RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LG_1LA0LD_1RE1LD_1RC0RE_0LB1LA_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1798_05 : ~halts (TM_from_str "1RB1RF_0LC1RB_1RA1RD_1LE0RD_0LE1LC_0RB1RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LB_1LA1LD_1RE0LD_0RE1RC_0LB1LG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1798_06 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RA_1RE1RD_1LF0RD_1RC0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD1LA_1LE1LD_1RF0LD_1LC0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1798_07 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD0RA_1LB0RG_0LB0LB_1RC---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD0LA_1RB0LG_0RB0RB_1LC---_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1798_08 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD1RG_1LE0LD_1RF0LB_---1RC_1RC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD1LG_1RE0RD_1LF0RB_---1LC_1LC0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1798_09 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RA_1LE---_1RB0LE_1LB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LA_1RE---_1LB0RE_1RB0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1798_10 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_0RE1LC_0LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_0LE1RC_0RF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1798_11 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1RE1RC_1LB---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1LE1LC_1RB---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1798_12 : ~halts (TM_from_str "1RB1RF_0RC1RE_0LC0LD_1LA1LD_0RA0RG_1LC0RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LE_0RC0RD_1RA1RD_0LA0LG_1RC0LF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1798_13 : ~halts (TM_from_str "1RB1RF_1LC---_0RF1LD_0RE1RD_0RC1RA_1LG0RC_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_0LF1RD_0LE1LD_0LC1LA_1RG0LC_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1798_14 : ~halts (TM_from_str "1RB1RF_1LC---_0RF1LD_0RE1RD_0RF1RA_1LG0RC_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_0LF1RD_0LE1LD_0LF1LA_1RG0LC_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1798_15 : ~halts (TM_from_str "1RB1RF_1LC---_1RE1LD_1LC0LC_1RA0RE_1RG1RA_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1798_16 : ~halts (TM_from_str "1RB1RF_1LC0LG_---1RD_1LE1RD_1LF0LE_0RA1RC_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RG_---1LD_1RE1LD_1RF0RE_0LA1LC_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1798_17 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RB0LD_0LE1LB_1RF0LD_1RB1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LB0RD_0RE1RB_1LF0RD_1LB1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1798_18 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LC0LD_1RA1RG_1LD1RE_1LD---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_0RC0RD_1LA1LG_1RD1LE_1RD---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1798_19 : ~halts (TM_from_str "1RB1RF_1LC1LG_0LG1RD_1RE1LD_0RF0RE_0LB0LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1798_20 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RD1RC_1LE0RC_1RA0LF_0LE1LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LG_1LD1LC_1RE0LC_1LA0RF_0RE1RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1798_21 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0RD_1LE1RD_---1RF_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1RD0LD_1RE1LD_---1LF_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1798_22 : ~halts (TM_from_str "1RB1RF_1RC0RC_0LD0RD_1RA1LE_1RC0LE_1RG1LB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LC_0RD0LD_1LA1RE_1LC0RE_1LG1RB_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1798_23 : ~halts (TM_from_str "1RB1RF_1RC1LA_1RD0RE_0LC---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RA_1LD0LE_0RC---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1798_24 : ~halts (TM_from_str "1RB1RF_1RC1RA_0LD1LA_1RA1LE_1RC0LE_0RG0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LA_0RD1RA_1LA1RE_1LC0RE_0LG0LD_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.
