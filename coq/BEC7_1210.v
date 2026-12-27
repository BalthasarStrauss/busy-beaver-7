(* BEC7_1210.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1210) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1210_00 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB1LG_---0RF_1RD0RA_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB1RG_---0LF_1LD0LA_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1210_01 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD0RA_1LB0RG_0LB---_1LA0RD_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD0LA_1RB0LG_0RB---_1RA0LD_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=0010 *)
Lemma bec7_1210_02 : ~halts (TM_from_str "1RB1RF_0RC0RF_0LD1RE_1LE0LC_0RB0LC_1RG---_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LF_0RD1LE_1RE0RC_0LB0RC_1LG---_0LA1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G D D (@nil Sym) (@nil Sym) [0;0;1;0] [1;0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1210_03 : ~halts (TM_from_str "1RB1RF_0RC1LE_1RD---_1LB0RA_0LB0RF_1LG1RF_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RE_1LD---_1RB0LA_0RB0LF_1RG1LF_0LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1210_04 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD1RC_1RE0LG_0LE1LA_1LE0RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD1LC_1LE0RG_0RE1RA_1RE0LF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=0 d1=1 *)
Lemma bec7_1210_05 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RE_1LE---_0LE1RC_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LE_1RE---_0RE1LC_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1210_06 : ~halts (TM_from_str "1RB1RF_1LB1RC_0RG1RD_0LE---_0LE1LA_1LE0RF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB1LC_0LG1LD_0RE---_0RE1RA_1RE0LF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1210_07 : ~halts (TM_from_str "1RB1RF_1LC---_0LE1LD_1LE0RG_1RA0LC_1RD1RE_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_0RE1RD_1RE0LG_1LA0RC_1LD1LE_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1210_08 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LD1LB_1RE0LC_0LA0RF_0RE0RG_---1RD") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1210_09 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RC0LB_1LE1LG_1RA---_0RA0RF_0LD1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1210_10 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LC0LD_1RE1LD_1LA0RA_0RG1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0RC0RD_1LE1RD_1RA0LA_0LG1LA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_1210_11 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RA0LD_0LE1RF_0LC1LD_0RA0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LF_1LA0RD_0RE1LF_0RC1RD_0LA0LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [0;0;1] [0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1210_12 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RE0LD_0LC1LB_0RF1LA_1RG---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0LE0RD_0RC1RB_0LF1RA_1LG---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1210_13 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LD0LC_1LE0LE_0RB0RA_0RG0RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1RD0RC_1RE0RE_0LB0LA_0LG0LA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1210_14 : ~halts (TM_from_str "1RB1RF_1LC1RG_0RE1RD_1LE1RC_0LE1LA_1LE0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LG_0LE1LD_1RE1LC_0RE1RA_1RE0LF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1210_15 : ~halts (TM_from_str "1RB1RF_1RC---_0LD1RG_1LE1LD_1RA0LC_1LB0RF_0LD0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1210_16 : ~halts (TM_from_str "1RB1RF_1RC0LE_0LD1LA_0LE1RD_1LB1LC_0RA0RG_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_1210_17 : ~halts (TM_from_str "1RB1RF_1RC0RE_0RD1LB_1LA---_0RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LE_0LD1RB_1RA---_0LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1210_18 : ~halts (TM_from_str "1RB1RF_1RC1LA_1RD1RB_1RE---_0RF1RE_1LG0RE_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RA_1LD1LB_1LE---_0LF1LE_1RG0LE_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1210_19 : ~halts (TM_from_str "1RB1RF_1RC1LE_1RD0RE_0LB---_0RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RE_1LD0LE_0RB---_0LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1210_20 : ~halts (TM_from_str "1RB1RF_1RC1LE_1RD0RE_1RE---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RE_1LD0LE_1LE---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1210_21 : ~halts (TM_from_str "1RB1RF_1RC1RC_0RD1RG_1LE1RD_0LE1LA_1LE0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LC_0LD1LG_1RE1LD_0RE1RA_1RE0LF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1210_22 : ~halts (TM_from_str "1RB1RF_1RC1RE_0RD0RD_1LA1RD_0LD---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LE_0LD0LD_1RA1LD_0RD---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1210_23 : ~halts (TM_from_str "1RB1RF_1RC1RF_1LD1RC_1LE0LD_0RA0RG_0RB0RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LF_1RD1LC_1RE0RD_0LA0LG_0LB0LE_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1210_24 : ~halts (TM_from_str "1RB1RG_0LB1LC_1LD---_1RE0LD_0RF0LD_1RF0RA_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1RC_1RD---_1LE0RD_0LF0RD_1LF0LA_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
