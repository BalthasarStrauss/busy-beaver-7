(* BEC7_079.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 79) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_079_00 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE1LF_1RB1LF_0LA0LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_079_01 : ~halts (TM_from_str "1RB0RA_0LC0LG_0RF1RD_0LE0LB_1LF1LD_1RA1LF_---0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_079_02 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LD1LB_1RE---_---1LF_1RA1LF_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_079_03 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LF1LD_0LE0LB_1LF1RB_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_079_04 : ~halts (TM_from_str "1RB0RA_0LC0RA_0RD1LD_0LE---_1LF0LC_1LG0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_079_05 : ~halts (TM_from_str "1RB0RA_0LC0RA_0RF1LD_0LE1LG_0LB0LE_1RA1LF_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_079_06 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LF1LD_0LE---_0RB0LE_1LG0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_079_07 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RG1LD_0LE---_1LF0LE_1LC0RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_079_08 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RG1LD_1LE1LB_0LF1LB_0LG---_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_079_09 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LE1LD_0LC0LB_1RA1LE_---0RG_0RE0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_079_10 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_1LC0LF_0RB0RD_1RB0LG_---1RB") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_079_11 : ~halts (TM_from_str "1RB0RA_0LC1RG_---1LD_0LE1LF_1RF0LD_1RA1LD_1RC1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_079_12 : ~halts (TM_from_str "1RB0RA_0LC1RG_0RF1LD_0LE1LB_1RF0LD_1RA---_1RC1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_079_13 : ~halts (TM_from_str "1RB0RA_0LC1RG_1LE1LD_0LC0LG_1RF0LD_1RA1LF_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_079_14 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0LA_1LE---_1RG0LF_0LB0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_079_15 : ~halts (TM_from_str "1RB0RA_1LC0LD_0RE1LD_0LB0RG_1LF1LE_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_079_16 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0LF_1RA1LE_0RF0LG_0RC---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_079_17 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LE_1RG1LE_---1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_079_18 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RE_1RA1LF_---1RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_079_19 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LA0LD_1LB0LD_0LC1RF_1RG---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_1RA0RD_1RB0RD_0RC1LF_1LG---_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_079_20 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LB---_1RA1LE_0RG0RF_0LD1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_079_21 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1RD_0LE1LD_0RB0LG_1RA1LF_---0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_079_22 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RG1LD_0LE---_0RF0LD_0LB0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_079_23 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LG1LD_0RD1LE_0LF---_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_079_24 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RB1LD_0LE---_0RF1LE_1LB1LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
