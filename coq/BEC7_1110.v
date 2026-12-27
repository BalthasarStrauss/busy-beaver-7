(* BEC7_1110.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1110) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1110_00 : ~halts (TM_from_str "1RB1LG_1LC1RF_---0RD_1LE0LD_1LA0LE_0RF0RA_0LB0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E F B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=01 *)
Lemma bec7_1110_01 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RA_1LG1LE_0LF0RD_1LA0LD_1LA---") c0.
Proof. solve_bec7_vm 1000%N 0%nat G B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1110_02 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1RB_0RF1LE_1LF1LB_---0LG_1LA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1110_03 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0RE_1LE0LF_0LA1LC_1RE1LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1110_04 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_0RA1LE_0LF0LE_1LA1LG_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1110_05 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD0RD_1RE0RD_1LB1RC_0LF0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD0LD_1LE0LD_1RB1LC_0RF0RA_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1110_06 : ~halts (TM_from_str "1RB1RA_0LC1RD_1RA1LB_0RA0LE_1RF1LE_0LG0RF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1110_07 : ~halts (TM_from_str "1RB1RA_1LC0LE_1RF1LD_1LA0LD_0RF0RC_1RG1LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RE_1LF1RD_1RA0RD_0LF0LC_1LG1RA_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1110_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LE0LD_0LC1LB_1RF1RE_1LB1RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RE0RD_0RC1RB_1LF1LE_1RB1LG_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1110_09 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LE0LD_0LC1LE_0RF0RG_1RF1LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0RE0RD_0RC1RE_0LF0LG_1LF1RB_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1110_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LB_1LB0RF_0LC1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC1RB_1RB0LF_0RC1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1110_11 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1LA1RF_---1RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1RA1LF_---1LG_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1110_12 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF1RG_0LD1RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF1LG_0RD1LE_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1110_13 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_---0RF_1RG---_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_---0LF_1LG---_1RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1110_14 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_1LB0RF_0RE1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_1RB0LF_0LE1LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1110_15 : ~halts (TM_from_str "1RB1RA_1LC0RF_---1LD_0LE0LD_0RA1RA_0RA1RG_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_---1RD_0RE0RD_0LA1LA_0LA1LG_1RE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1110_16 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LD1LD_1RE0LF_0RE1LA_0LC0LA_---0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;0;1] [0;0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1110_17 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RD1LB_1LE0RD_0RA0LB_1LE1LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1110_18 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD0RF_0LD1LE_1LG1LB_0RC1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RB_1RD0LF_0RD1RE_1RG1RB_0LC1LF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1110_19 : ~halts (TM_from_str "1RB1RB_0RC0LE_1LD1RA_1LB0RG_0LB1LF_0RD---_1RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RE_1RD1LA_1RB0LG_0RB1RF_0LD---_1LD1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1110_20 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LF1LD_0LE---_0LB0LE_1RG1LF_1RE0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1110_21 : ~halts (TM_from_str "1RB1RB_1LC0RB_0LC0LD_1RE1LD_1LF0RF_1RG1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LB_0RC0RD_1LE1RD_1RF0LF_1LG1LF_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1110_22 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0LG_1LE1RA_1RF1RE_1LC0RE_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1LD0RG_1RE1LA_1LF1LE_1RC0LE_0RC1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1110_23 : ~halts (TM_from_str "1RB1RC_0LC---_1LD1RC_1RG1RE_1LF0RE_0LF0LD_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1RD1LC_1LG1LE_1RF0LE_0RF0RD_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1110_24 : ~halts (TM_from_str "1RB1RC_0RC0LF_1LD0RB_1RA0RE_0RF0LF_1LG---_0LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G C B [1] [0] [0;1] [1;0] 5000%N. Qed.
