(* BEC7_1780.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1780) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1780_00 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE1LB_1LF---_0LA1LF_0LD1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1780_01 : ~halts (TM_from_str "1RB0LG_1RC1RE_0RD0RD_1LA0RF_1LD---_1RD1RF_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_0LD0LD_1RA0LF_1RD---_1LD1LF_0RA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1780_02 : ~halts (TM_from_str "1RB0RA_0LB0LC_1RD0RE_1LE1LG_1LF0LD_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1780_03 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RF_1LE0LD_1RF1LG_1RA1LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1780_04 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1LF_0LE---_1RA1LD_1RA1LG_1LF0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1780_05 : ~halts (TM_from_str "1RB0RA_0LC0LB_1LE0RD_1RC1RC_1RG1LF_0LB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1780_06 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LE1LD_0LC0LB_0RF1LF_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1780_07 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LE1LD_0LC0LD_1RF---_1RA1LF_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1780_08 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LE0LD_1RC---_1LG0LF_0RB0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1780_09 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LF1LD_0LE---_1LF0LE_1LG0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1780_10 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LF1LD_0LE1RG_0LB0LE_1RD---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1780_11 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RD1LB_1LE---_1LG0LF_1LD0LF_1RB1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1780_12 : ~halts (TM_from_str "1RB0RA_0LC1LD_1RG1LD_1LE1LB_0LF0RF_0LG---_1RA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1780_13 : ~halts (TM_from_str "1RB0RA_0LC1LF_1RG0LD_1RE1LC_1LB---_0LE1LB_1RA1RE") c0.
Proof. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1780_14 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_0LC0LF_1RA1LE_---0LG_1LE1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1780_15 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LF0LD_1RE0LC_1RC---_1LG1LD_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1780_16 : ~halts (TM_from_str "1RB0RA_0LC1RF_0LE1LD_0LC0LE_1RA1LC_0LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1780_17 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LE1LD_1LC1LE_0RF0LG_---1RA_1LC0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1780_18 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LD_1RC0LF_1RC0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1780_19 : ~halts (TM_from_str "1RB0RA_0RC0LB_0LD1LG_1LE---_1RC0LF_0LB0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1780_20 : ~halts (TM_from_str "1RB0RA_0RC0RE_1RD0LC_0LB0LA_1LF0RG_1LC1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LE_1LD0RC_0RB0RA_1RF0LG_1RC1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1780_21 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LC0LD_1LE---_1RA1LE_0RG0RF_1LG0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1780_22 : ~halts (TM_from_str "1RB0RA_1LC0LD_0LE1LD_0LB0RG_0LF---_1RF1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1780_23 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1LF0LG_1RA1LB_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1780_24 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_1RE1LF_---1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.
