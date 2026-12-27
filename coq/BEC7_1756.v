(* BEC7_1756.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1756) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1756_00 : ~halts (TM_from_str "1RB0RA_0LC0LF_1RD1LB_0LE---_1RA1LE_0LC0RG_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1756_01 : ~halts (TM_from_str "1RB0RA_0LC0LG_0RD1RD_0LE0LB_1LF1LD_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1756_02 : ~halts (TM_from_str "1RB0RA_0LC0LG_1RE1LD_0RE0LB_0LF1LB_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1756_03 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RD0LD_1RA0LE_1RF1LF_1RG1LA_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1756_04 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1RB_0LF1RC_0LG---_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1756_05 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1RE1LB_0LF1LE_0LG---_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1756_06 : ~halts (TM_from_str "1RB0RA_0LC1LD_1RG1LD_1LE1LB_0LF---_1RE0LG_1RA1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1756_07 : ~halts (TM_from_str "1RB0RA_0LC1LF_1RD1LB_0LE0LD_1RA1LD_---1RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1756_08 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_1LC0LF_0RB1RF_1LD1LG_---0RD") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1756_09 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_1LC0LF_0RB1RF_1RB0LG_---1RB") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1756_10 : ~halts (TM_from_str "1RB0RA_0LC1RC_0LG1LD_0LE0LG_0LF---_1RA1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1756_11 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LD1LC_0LE0LE_1LF1LE_1RG1RD_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1756_12 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LD1LC_0LE0RE_0LF1LE_1RG1RD_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1756_13 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RE1LD_1LB1RF_1RA1LF_1LE0LG_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1756_14 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0LA_1LE---_1LG0LF_0LB0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_1756_15 : ~halts (TM_from_str "1RB0RA_0RC0LF_1RD1RB_0RE1RA_1LF---_1LB1LG_1LC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1756_16 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0LB_1LE0LD_1LF1LC_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1756_17 : ~halts (TM_from_str "1RB0RA_0RC1RA_1LD0LE_0RC0LD_1LF---_1LG1LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=1 *)
Lemma bec7_1756_18 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_0LF---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1756_19 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LE_0RG1RG_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1756_20 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_1RF---_0LG1RF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1756_21 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LF0LD_1LE0RC_1LB0LG_1RA1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1756_22 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0LG_0RG1LF_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1756_23 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RF_1RA1LE_1RG---_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1756_24 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RF1LD_0LE0RF_1LC0LG_1RA1LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
