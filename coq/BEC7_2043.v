(* BEC7_2043.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2043) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2043_00 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RC0LE_1LA0LF_1LG---_1LD0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2043_01 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RD1LE_1LA0LF_1LE0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2043_02 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE1LD_0RE0LF_1RA1RC_0LD0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2043_03 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE1LD_1LB0LF_0LF---_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2043_04 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RF1LD_0RE0LF_1RA1RC_0LD0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2043_05 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LG_0LF---_1LC1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2043_06 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LF_---1LF_1LG0LE_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2043_07 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LA0LE_1LF0LG_1LC1LB_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2043_08 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LA0LE_1LF0LG_1RA1RE_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2043_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LF_0LG1LF_1LA0LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2043_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LF_0LG1LF_1LC0LE_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2043_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LG_0LF0RE_1LG---_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2043_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RG1LD_1LE0LF_0LF---_1RA0LG_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2043_13 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LA_1LE1RB_0LF1LA_0LG---_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=1 *)
Lemma bec7_2043_14 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LA_1RE1LE_1RF1LG_1RC1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B C [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2043_15 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RA_1LE0LF_0LG0RD_1LC---_1LA0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2043_16 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RE_1LE1LF_0LF0RE_1LA0LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2043_17 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE0LF_---1RC_1RG1LF_1RF1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2043_18 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_1LG0RD_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2043_19 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_1LG0RE_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2043_20 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0LE_1RG0LF_1RC1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2043_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0LF_1RC0LD_---0LG_1LA1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2043_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1LE_1RC0LF_1RC1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2043_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RB_0LE---_1LG1LF_0LD0LB_1RA1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2043_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RB_0LE---_1LG1LF_0LD1LC_1LA0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
