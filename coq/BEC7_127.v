(* BEC7_127.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 127) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_127_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LB_0LE1LD_1RA0LF_---1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_127_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LA1LC_0LF0RA_1LG1LC_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_127_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RF_0LE1LD_1LA0LG_1RC0LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_127_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_1RB1LF_0RG---_---1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_127_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_1RG1LF_0LE---_1LG1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_127_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LF1RE_1LF---_0LG1LC_1RB1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_127_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1RE1LC_0LE0LF_1RB1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_127_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LG_1LF1LE_0LF0LC_1LA0LD_---0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_127_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_1RA1LE_0LF0LD_1LD0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_127_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD---_0LE1LA_1LF0LG_1LA0LG_0LE0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_127_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0LB_0LE1LB_1LF1LG_1LA0LD_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_127_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD1RB_0LE0LG_1LF0LD_1LA1LD_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_127_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LC1LD_0LF1RE_---0LA_1RG1LF_0LA1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_127_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LB1LE_0LG0LF_0RB---_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_127_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LE_1RA1LE_0LC0RF_1RG0LB_---0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_127_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG0LE_1RG1LF_0RB---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_127_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LG1LE_1LB1LF_0RD---_1LG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_127_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_1LE0RD_0LF0LG_1LF0LA_---1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_127_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RF_1LA1LE_0LG0LC_---1LA_1LD0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_127_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RG_1LC0LE_1RF1LE_0RD0LA_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_127_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RG_1RA1LE_0LF0RB_1LC0LF_---1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_127_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LA_0LF0LE_1LG1RD_1RA0RB_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_127_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LF_---1RE_1LG0LC_0LG0RF_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_127_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1LF_1LG1RE_---0LC_0LD1LA_1RF0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_127_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_0LE1LD_1LF0LE_1RA0LG_---0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
