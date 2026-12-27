(* BEC7_627.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 627) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_627_00 : ~halts (TM_from_str "1RB1RE_0LB0LC_1LD0LG_1RE1LD_1RF0RE_1LC1LA_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_627_01 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1RD_1LE1RF_1RB0LE_0LA0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1LD_1RE1LF_1LB0RE_0RA0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_627_02 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_0LA1RG_1LF0RE_0LF0LA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_0RA1LG_1RF0LE_0RF0RA_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_627_03 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_1LA0RG_1LF0RE_0LF0LA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_1RA0LG_1RF0LE_0RF0RA_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_627_04 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_1RC---_1LG0RF_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_1LC---_1RG0LF_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_627_05 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LB_0RD1LE_0RA0LF_1RF1LG_1RD0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=01 d1=11 *)
Lemma bec7_627_06 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LA0LC_0RD1RB_1RB0LF_---1LG_0RG0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C D B [0;1] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_627_07 : ~halts (TM_from_str "1RB1RE_1RC0RE_1RD---_1LE1RF_0RA1RF_1LG0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LE_1LD---_1RE1LF_0LA1LF_1RG0LF_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_627_08 : ~halts (TM_from_str "1RB1RE_1RC1RE_1RD0RG_1LB---_1LF0RE_0LF0LA_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LE_1LD0LG_1RB---_1RF0LE_0RF0RA_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_627_09 : ~halts (TM_from_str "1RB1RE_1RC1RG_0RD0RF_0LD0LA_1LD0RE_1LA1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LG_0LD0LF_0RD0RA_1RD0LE_1RA1LF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_627_10 : ~halts (TM_from_str "1RB1RF_0LB1LC_1RD1LF_1RE1RD_1RF---_1LB0RG_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RB1RC_1LD1RF_1LE1LD_1LF---_1RB0LG_0LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_627_11 : ~halts (TM_from_str "1RB1RF_0LC1RD_---1LD_1LE1LG_1RA0LC_1RG1LF_0LE0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_627_12 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB1RD_---0RF_1RG0RA_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB1LD_---0LF_1LG0LA_1RB1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_627_13 : ~halts (TM_from_str "1RB1RF_0RC0LG_0RD1RA_0LE1RA_1RF---_1LB1RE_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RG_0LD1LA_0RE1LA_1LF---_1RB1LE_1RC0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_627_14 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1RE---_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1LE---_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_627_15 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD1RA_1LE0RA_1RB0LE_1RB0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD1LA_1RE0LA_1LB0RE_1LB0LD_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_627_16 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_0LC1LB_1RB0RA_1RB1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_0RC1RB_1LB0LA_1LB1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_627_17 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LC0LD_1RA1RG_1LD1RE_1LC---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_0RC0RD_1LA1LG_1RD1LE_1RC---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=01 *)
Lemma bec7_627_18 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LC0LD_1RE0RG_1RF---_0RB1RD_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LF_0RC0RD_1LE0LG_1LF---_0LB1LD_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_627_19 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RE0LD_0LC1LG_0RB1RA_1RB1RE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LF_1LE0RD_0RC1RG_0LB1LA_1LB1LE_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_627_20 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RE0LD_0LC0RE_1LB0RA_0RD---_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0LE0RD_0RC0LE_1RB0LA_0LD---_1LB1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_627_21 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RD0LC_0LB1RE_1LB---_1LG0RC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_0LD0RC_0RB1LE_1RB---_1RG0LC_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_627_22 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD1RC_1LE0LD_0RA0RG_0RA---_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RE_1RD1LC_1RE0RD_0LA0LG_0LA---_1LA0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_627_23 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD1RB_0RE0LD_1LC1RA_0RG---_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD1LB_0LE0RD_1RC1LA_0LG---_0RE0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_627_24 : ~halts (TM_from_str "1RB1RF_1RC1RB_0LC0RD_1LE1RG_1LA---_1LC0RF_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LB_0RC0LD_1RE1LG_1RA---_1RC0LF_0RF1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
