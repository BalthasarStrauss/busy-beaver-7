(* BEC7_1112.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1112) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1112_00 : ~halts (TM_from_str "1RB1RF_0LB0LC_1RD1RG_1RE---_1LA0RF_1LC1RF_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RB0RC_1LD1LG_1LE---_1RA0LF_1RC1LF_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1112_01 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB1RD_---0RF_1RG0RA_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB1LD_---0LF_1LG0LA_0RD1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1112_02 : ~halts (TM_from_str "1RB1RF_0RC0LE_1RD---_1LB0RA_1RF0RE_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RE_1LD---_1RB0LA_1LF0LE_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1112_03 : ~halts (TM_from_str "1RB1RF_0RC1LB_1RD1RC_1LE---_---1LA_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RB_1LD1LC_1RE---_---1RA_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1112_04 : ~halts (TM_from_str "1RB1RF_0RC1RA_0LD0RD_1LE0RD_1RB0LE_1RG1LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LA_0RD0LD_1RE0LD_1LB0RE_1LG1RD_1RF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1112_05 : ~halts (TM_from_str "1RB1RF_0RC1RA_1LD0RC_0LD0LE_1RA1LF_0RA1RG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LA_1RD0LC_0RD0RE_1LA1RF_0LA1LG_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1112_06 : ~halts (TM_from_str "1RB1RF_0RC1RC_0RD1RC_1LE---_1LA---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LC_0LD1LC_1RE---_1RA---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1112_07 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1RE---_1LE0RF_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1LE---_1RE0LF_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1112_08 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_0LC0LG_1RF---_1RA0RB_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_0RC0RG_1LF---_1LA0LB_0LA1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1112_09 : ~halts (TM_from_str "1RB1RF_1LC1RC_0LE1RD_---0RE_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LC_0RE1LD_---0LE_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1112_10 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD0RB_0RA0LE_0LD1LC_1LC1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD0LB_0LA0RE_0RD1RC_1RC1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1112_11 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0LE_0RA1LC_0RB0LC_1RE---_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD0RE_0LA1RC_0LB0RC_1LE---_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1112_12 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0LE_0RE0LD_1LC1RA_0RB---_1LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD0RE_0LE0RD_1RC1LA_0LB---_1RD1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1112_13 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1RB_0RE0LD_1LC1RA_0RB---_1RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD1LB_0LE0RD_1RC1LA_0LB---_1LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1112_14 : ~halts (TM_from_str "1RB1RF_1RC1LA_1LD1RC_0LE0LD_1RE0RF_1LD1RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RA_1RD1LC_0RE0RD_1LE0LF_1RD1LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1112_15 : ~halts (TM_from_str "1RB1RF_1RC1LB_0RD0RC_1LE0LA_0LF0RD_1LA1LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1112_16 : ~halts (TM_from_str "1RB1RF_1RC1LE_1RD0LA_1RE---_1LC0RA_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RE_1LD0RA_1LE---_1RC0LA_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1112_17 : ~halts (TM_from_str "1RB1RF_1RC1LG_1LD---_1RF1LE_1LD0LE_1RA0RF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1112_18 : ~halts (TM_from_str "1RB1RF_1RC1RA_0LD0RD_1RA1LE_1RC0LE_0RG---_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LA_0RD0LD_1LA1RE_1LC0RE_0LG---_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1112_19 : ~halts (TM_from_str "1RB1RG_0LC---_0LD1RC_1RA0RE_1LF1RE_1LD0LF_0RC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0RD1LC_1LA0LE_1RF1LE_1RD0RF_0LC0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1112_20 : ~halts (TM_from_str "1RB1RG_0RC---_1RD0LC_0RE1RD_1LF1RA_1LC0RC_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1LD0RC_0LE1LD_1RF1LA_1RC0LC_1LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_1112_21 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RF_0LE0LB_1LF0LD_0RA1RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD1LF_0RE0RB_1RF0RD_0LA1LC_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;0;0;1] [1;0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1112_22 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1RC_0LD1LA_0RC1RF_1LD---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD1LC_0RD1RA_0LC1LF_1RD---_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1112_23 : ~halts (TM_from_str "1RB1RG_1LC---_1LE0RD_1RC1RD_1RA0LF_0LE1LC_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1RE0LD_1LC1LD_1LA0RF_0RE1RC_1LC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1112_24 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LC0LD_0LE1LG_0RF1LD_1RA---_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0RC0RD_0RE1RG_0LF1RD_1LA---_0LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
