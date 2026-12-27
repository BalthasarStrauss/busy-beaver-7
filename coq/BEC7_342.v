(* BEC7_342.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 342) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_342_00 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LG1LD_1LE0LF_1RC0LD_1LC---_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_342_01 : ~halts (TM_from_str "1RB0RA_0LC1RA_1RE1LD_1LC1LG_1RA1LF_1LE0LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_342_02 : ~halts (TM_from_str "1RB0RA_0LC1RC_0LG1LD_0LE0LF_0LF---_1RA0RB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_342_03 : ~halts (TM_from_str "1RB0RA_0LC1RG_1RA1LD_1LE0LF_1RC1LB_0LE1LF_---1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_342_04 : ~halts (TM_from_str "1RB0RA_0RC0LE_1RD1RA_1LB1RC_1LF0LE_1LG0LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RE_1LD1LA_1RB1LC_1RF0RE_1RG0RA_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E A [0;1] [0;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_342_05 : ~halts (TM_from_str "1RB0RA_0RC0LF_0LD---_1LE0LC_1LG1LF_0LD0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_342_06 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LD0LF_1RE1LC_1LG1LB_0LD---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_342_07 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0LB_1LE0LD_1LF1LC_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_342_08 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB1RF_1RA1LE_0LG---_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_342_09 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0LF_1RA1LE_0RG---_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_342_10 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RE_1RA1RF_0LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_342_11 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LE0LE_0RB1LG_1RA1LF_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_342_12 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LG1LD_0RE---_---1LF_0LB0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_342_13 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE0LD_1LB0RE_1RA1LE_0LB0LG_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_342_14 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LB1RA_1RA1LE_0LG0RE_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_342_15 : ~halts (TM_from_str "1RB0RA_1LC0LG_---1LD_0LE1RB_1RF1LE_1LE1RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_342_16 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE1LD_0LB---_0RE1LF_1RA1LF_0LB0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_342_17 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_1RD1LE_---0LF_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_342_18 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF0LD_1RE---_1LE0LF_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_342_19 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF1LD_1RD1LE_---0LB_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_342_20 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RG1LD_0LE0LF_1RD1LE_---0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_342_21 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RD0LC_0RE---_1LG0LF_1LE1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_342_22 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LE0LD_1RE0LG_1LE0LF_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_342_23 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LG0LD_0LE1LF_1RA---_1RA1LF_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_342_24 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RF1LD_1RC0LE_1LC0LD_---1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
