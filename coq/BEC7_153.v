(* BEC7_153.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 153) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_153_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RA_0LE---_1LF1RE_0LG1LD_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_153_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RC_1LE0RA_0LF1LA_1RC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_153_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RE_1LE---_0LF1LA_0LG1RD_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_153_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RE_1LE---_0LF1RA_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_153_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RE_1LE0RE_0LF0RD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_153_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE1LA_0LG1LF_1LE---_1RA0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_153_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RG_1LE---_0LF1LC_1RA0LG_0LA1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_153_07 : ~halts (TM_from_str "1RB1LA_0RC0RB_0RD0LG_0RE0LC_1LE0LF_1RD1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_153_08 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD---_0RE0LF_0LC1RD_0LG0RC_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_153_09 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE0LF_---1RC_1RG1LF_1LF1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_153_10 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE0LF_1RC1LE_0RB0LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_153_11 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0RE1LE_1RC1LF_1LG0RG_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_153_12 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE---_1LC0LF_1RG1LF_0RC0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_153_13 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1LF_---0LF_1RC1LG_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_153_14 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1LE_1RD0LC_0LF1LB_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_153_15 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RA_1RE---_1LA0LF_1LD1LG_0LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_153_16 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RB_0LE0LD_1LG0LF_1RC---_1LA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_153_17 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0LE1LF_---1RF_1RG0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_153_18 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LB0LE_0LF1LE_1LA1LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_153_19 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LB0LE_0RF1LE_1LF1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_153_20 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LC1LE_0RF0LF_---0LG_1LA0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_153_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LE_1LF1LE_1RF0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_153_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE1LF_1LG0RC_---0LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_153_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE1LG_---1LF_0LA1LF_1RF0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_153_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE0LE_0LF1LE_1LG---_1RB1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.
