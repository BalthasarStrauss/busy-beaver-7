(* BEC7_868.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 868) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_868_00 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LD1LB_1RE---_0LF1RE_1RA1LF_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_868_01 : ~halts (TM_from_str "1RB0RA_0LC0LG_1RE1LD_1LB0LF_1RA1LF_1LE0LE_---1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_868_02 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1LE0LD_1LF0LG_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_868_03 : ~halts (TM_from_str "1RB0RA_0LC0RA_0RD1LD_0LE---_1LF0LC_1RG0RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_868_04 : ~halts (TM_from_str "1RB0RA_0LC0RC_0LF1LD_0LE0LG_1LF0LA_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_868_05 : ~halts (TM_from_str "1RB0RA_0LC0RG_1RA1LD_1RD1RE_0LF1LE_1RC0LF_---1RF") c0.
Proof. solve_bec7_vm 1000%N 4%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=1 *)
Lemma bec7_868_06 : ~halts (TM_from_str "1RB0RA_0LC0RG_1RE1LD_0LB1LG_1LF0LA_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 1000%N 4%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_868_07 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1LB_0LF---_0LG---_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_868_08 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1LB_0LF---_0LG1RD_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_868_09 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1LF_0LF0RF_0LG---_1RA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_868_10 : ~halts (TM_from_str "1RB0RA_0LC1LG_0LF1LD_0LE0LF_0RB---_1RA1LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_868_11 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RB1LD_0LE0LG_0LF---_1RC1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_868_12 : ~halts (TM_from_str "1RB0RA_0LC1RA_0RE1LD_1LC0LE_---0LF_1LG1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=0011 *)
Lemma bec7_868_13 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_0LB1LF_1RB---_1LG0LF_1LC1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F A B [0] [1] [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_868_14 : ~halts (TM_from_str "1RB0RA_0LC1RD_1RA1LD_1LE1RF_0LB---_0LG1LF_1RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_868_15 : ~halts (TM_from_str "1RB0RA_0LC1RG_1LD1LC_0LE1RE_1LF0LE_1RA1LE_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat E A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_868_16 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0LE_0RC0LD_1LF---_1RG1LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_868_17 : ~halts (TM_from_str "1RB0RA_0RC1LC_0LD0RG_1LE0LC_1LF1LC_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_868_18 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD---_1LE0LD_1RG1LF_1RE0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_868_19 : ~halts (TM_from_str "1RB0RA_1LC0LD_0RE1LD_0LB0RG_1LF1LE_1RA1LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_868_20 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0LF_1RA1LE_0RF1LG_0RE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_868_21 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_1RF---_---1LG_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=001 *)
Lemma bec7_868_22 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LD0LB_1RA1LB_1LD1LF_0RG1LG_---1RD") c0.
Proof. solve_bec7_vm 1000%N 0%nat B A A [1] [0] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_868_23 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RF1LD_0RD1LE_0LB0RG_1RA1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_868_24 : ~halts (TM_from_str "1RB0RA_1LC0LF_0LF1RD_0LE1LD_0RB1LG_1RA1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
