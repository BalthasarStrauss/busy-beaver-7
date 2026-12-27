(* BEC7_520.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 520) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_520_00 : ~halts (TM_from_str "1RB0RA_0LB1LC_1LD0RG_0LE---_1RF0LG_0LG1RA_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_520_01 : ~halts (TM_from_str "1RB0RA_0LC0LA_0LD1LC_1RE0LF_1RA1LE_0LG1LD_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_520_02 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LD1LB_1RE---_1RA1LE_0LC1RG_0LG0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_520_03 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RF1LD_0LE0LG_0LB1LF_1RA1LF_---0LC") c0.
Proof. solve_bec7_vm 1000%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_520_04 : ~halts (TM_from_str "1RB0RA_0LC1LG_0LD1LC_1RE0LF_1RA1LE_0LB1LD_---0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_520_05 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RE1RD_0LE---_1RA1LF_1RF1LB_0LD1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_520_06 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1LE---_1LF1LC_1RB1LG_1LC0LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat C A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_520_07 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LC_1RC0LD_1RG1LC_---1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_520_08 : ~halts (TM_from_str "1RB0RA_0RC---_1RD1LG_0LE0LB_1LF0LE_1LG0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_520_09 : ~halts (TM_from_str "1RB0RA_0RC0LF_0LD0LG_1RE1LD_1RC0LF_---1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_520_10 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0LF_1RA1LE_0RF1LG_1RA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_520_11 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_0RF1RF_1RA1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_520_12 : ~halts (TM_from_str "1RB0RA_1LC0LF_0LF1LD_0LE---_0RB1LE_1RA1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_520_13 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LB---_1RA1LE_0LB1LG_0RG0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_520_14 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RG0LD_0RE---_1LD1LF_0LB0RG_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_520_15 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LF1LD_0LE1RE_0RB1LE_0RA---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_520_16 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LD0LD_0LE0RC_0LF0RC_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_520_17 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF0LD_1RE---_1LE0LF_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_520_18 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0RE---_0LB1LE_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_520_19 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE1LD_0LE---_1RC1LF_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_520_20 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LG1LD_1RE---_1LC0LF_0LB1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_520_21 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RF0LD_1LE---_1LC0LG_1RA1LF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_520_22 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LD1LA_1LE0RE_1LE0LF_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_520_23 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LE0LD_1RA0LG_1LE0LF_1RA1LF_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_520_24 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LE1LD_1RB1LG_1LE0LF_1RA1LF_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
