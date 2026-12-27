(* BEC7_087.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 87) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_087_00 : ~halts (TM_from_str "1RB1LG_0LC1LE_1LA0LD_1LC---_1RF1LE_0LG0RF_0RE1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_087_01 : ~halts (TM_from_str "1RB1LG_0RC0LD_1RD0RB_0LE1RB_---0LF_1LF0LG_0LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_087_02 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RC_1LE0LF_1LF1LD_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=11 *)
Lemma bec7_087_03 : ~halts (TM_from_str "1RB1LG_0RC1LA_1RD---_1RE0RD_0RF0RE_1LA0LB_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1RA_1LD---_1LE0LD_0LF0LE_1RA0RB_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E G A [1] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_087_04 : ~halts (TM_from_str "1RB1LG_1LB1RC_1RE1RD_1RC0RD_1LF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB1LC_1LE1LD_1LC0LD_1RF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_087_05 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LC_1RA0LE_1LF1RE_1RD0LA_---1RB") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_087_06 : ~halts (TM_from_str "1RB1LG_1LC1LE_---1RD_0LG1LB_1RF1LE_1RD0RF_0LA1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_087_07 : ~halts (TM_from_str "1RB1LG_1LC1RA_0LA0LD_0RE0LD_1LF1RG_1LD---_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0RA0RD_0LE0RD_1RF1LG_1RD---_1RE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_087_08 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_1LB1RE_---1RF_1LE0RG_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_1RB1LE_---1LF_1RE0LG_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_087_09 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LD1RC_0RB0LD_1LA0RF_1RB0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_1RD1LC_0LB0RD_1RA0LF_1LB0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_087_10 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LC1RD_0LD1LE_0LG1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_087_11 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD1LE_1LF1LE_0LA1LF_1RB0LC_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_087_12 : ~halts (TM_from_str "1RB1LG_1RC0RC_0LD0RB_1LB1LE_1LF1LC_---1RA_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_087_13 : ~halts (TM_from_str "1RB1LG_1RC0RD_1RD---_1RE1RD_1LF0RE_0LF0LA_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LD_1LD---_1LE1LD_1RF0LE_0RF0RA_1LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_087_14 : ~halts (TM_from_str "1RB1LG_1RC0RE_0RD0RC_1LA1RF_1LF0RE_0LF0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0LE_0LD0LC_1RA1LF_1RF0LE_0RF0RA_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_087_15 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_0RB1LE_1RD0LF_1LA1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_087_16 : ~halts (TM_from_str "1RB1LG_1RC1LB_1LD0RC_0RD0LE_1RB1LF_1LA0LF_---1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_087_17 : ~halts (TM_from_str "1RB1LG_1RC1LE_1RD1LC_0LB0RD_---0LF_1LB0LA_1RC0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_087_18 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD0RD_0RE1RD_1LF1RE_0LG0LF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD0LD_0LE1LD_1RF1LE_0RG0RF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_087_19 : ~halts (TM_from_str "1RB1RA_0LC1LB_1LE1LD_0LB0RB_1RF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_087_20 : ~halts (TM_from_str "1RB1RA_1LC---_0RE1LD_1LE0LD_0RF1LA_1RB1RG_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC---_0LE1RD_1RE0RD_0LF1RA_1LB1LG_1LC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_087_21 : ~halts (TM_from_str "1RB1RA_1LC---_0RF1LD_1RE1RG_0RA0RC_0LF0LD_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC---_0LF1RD_1LE1LG_0LA0LC_0RF0RD_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_087_22 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC0LA_0RF---_1RG0RC_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_0LE0RD_0RC0RA_0LF---_1LG0LC_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_087_23 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_1RF---_1RG0RB_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_1LF---_1LG0LB_1RD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_087_24 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LA0LD_0LE0LG_1RF---_1RA1RF_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_1RA0RD_0RE0RG_1LF---_1LA1LF_0RC1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [0;0;1] [0;1;1] 5000%N. Qed.
