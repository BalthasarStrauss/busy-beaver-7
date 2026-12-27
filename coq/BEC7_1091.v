(* BEC7_1091.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1091) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1091_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LG1LE_1RF1LG_---1RB_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1091_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1LE0RC_0LF1RA_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1091_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_1LG1LE_0LG0LF_0RA---_1LA0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1091_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0LG_1LC0LE_1LF---_1RA1LD_0LC0RA") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1091_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RC_1LD0LE_1LG1LF_1RC---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1091_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LF1LE_0LG1LD_0RG---_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1091_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LE1LB_1LF0RF_1LF0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1091_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RC_0LF0LE_---0RC_1RG1LF_1RF0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1091_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1RD---_0LE1LA_1RB1LF_0LD0LG_0LF1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1091_09 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD1RE_0RC1RD_1LF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD1LE_0LC1LD_1RF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1091_10 : ~halts (TM_from_str "1RB1LA_1RC0RG_0RD0RE_0RE1RD_1LF1RE_0LA0LF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_0LD0LE_0LE1LD_1RF1LE_0RA0RF_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1091_11 : ~halts (TM_from_str "1RB1LA_1RC0RG_0RD1RG_0RE---_1LF0RE_0LF1RG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_0LD1LG_0LE---_1RF0LE_0RF1LG_0RA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1091_12 : ~halts (TM_from_str "1RB1LA_1RC0RG_0RD1RG_1RE---_1LF1RE_0LC0LF_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LG_0LD1LG_1LE---_1RF1LE_0RC0RF_0RA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1091_13 : ~halts (TM_from_str "1RB1LB_1LA0LC_0LB1RD_0RE---_0RF0RC_0RG1RF_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RA0RC_0RB1LD_0LE---_0LF0LC_0LG1LF_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1091_14 : ~halts (TM_from_str "1RB1LC_0LA---_1RD1LC_1RA0RE_0RF1RE_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1LD1RC_1LA0LE_0LF1LE_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1091_15 : ~halts (TM_from_str "1RB1LC_0LA0RG_1LD---_1RE1LA_1LF1LE_0RD0LE_0RB1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1091_16 : ~halts (TM_from_str "1RB1LC_0LC---_1LD1RC_1LE0LD_0RF1RA_0RG1RE_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC---_1RD1LC_1RE0RD_0LF1LA_0LG1LE_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1091_17 : ~halts (TM_from_str "1RB1LC_1LA1LF_0LD0LF_0LE1LD_1RF---_1RG0LF_0RG1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1091_18 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LG_0LE1LG_1RF0LE_0RF1RB_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1091_19 : ~halts (TM_from_str "1RB1LC_1LB1RA_1LA0LD_1RE0LC_0LF0RG_---0RD_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RB1LA_1RA0RD_1LE0RC_0RF0LG_---0LD_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1091_20 : ~halts (TM_from_str "1RB1LC_1RC1RB_1LD0RB_1RF0LE_0LD1LE_0RC0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LB_1RD0LB_1LF0RE_0RD1RE_0LC0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1091_21 : ~halts (TM_from_str "1RB1LD_0LC1RD_1LA0LC_0RE0RG_1RF---_0LD1RE_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LD_1RA0RC_0LE0LG_1LF---_0RD1LE_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1091_22 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LD1RC_0RB0LD_---0RF_1RA0RG_0LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LE_1RD1LC_0LB0RD_---0LF_1LA0LG_0RG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1091_23 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_---1LC_1LB1LE_0RC1RG_1RC0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1091_24 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_1RE1RF_1RG---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_1LE1LF_1LG---_1RB0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.
