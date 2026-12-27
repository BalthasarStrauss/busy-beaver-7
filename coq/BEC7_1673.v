(* BEC7_1673.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1673) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1673_00 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RD0LB_0LE1RC_1LF1LD_1LA0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1673_01 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RF0LD_1LE0RA_1LF0LG_1RA0LD_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1673_02 : ~halts (TM_from_str "1RB1LA_1LC1LE_0LA1LD_0LE1LG_1RF0LE_0RF0RB_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1673_03 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0RE1LG_0RE0RB_1RE0LF_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1673_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE0RA_1LG0LF_1LE---_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1673_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1LA_1LF0LG_1RC0RE_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1673_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RB_1LG0LF_1LE---_0RA1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1673_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF0LE_1RB1RA_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1673_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1RD_0LD1LE_0LF1RB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1673_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LA1RE_0LF0RA_1LG1LC_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1673_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LG_1LF1LE_0LD0LC_1RA1LE_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1673_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1LE0LE_1RD0LF_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1673_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1LF1LE_0LF1RC_1LG0LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1673_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_---1LE_0LF1LA_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1673_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LE1LC_1RB1LF_0LG---_1RB1LD") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1673_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_1LF1LE_0LF1RB_1LA0LG_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1673_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RD_0LA1LE_0LF1RA_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_1673_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RE_0LG1LC_0LD1RF_0LA---_1RB1LD") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1673_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0LE_1LD0RC_1LF1RG_1LG0LA_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1673_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_0LG1LE_0LF1LF_0RC1LF_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1673_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LF1LE_0LF1LD_0RC1LG_---0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1673_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LE_1LG1LE_0LC0RF_1RB0LB_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1673_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1RA1LE_0LC0LF_1LD---_0LF0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1673_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RB_1LA0LE_1LF1LC_0RE0LG_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1673_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RB_0LE1LD_1LF0LE_1RA1LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
