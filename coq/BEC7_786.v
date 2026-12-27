(* BEC7_786.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 786) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_786_00 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA0LD_1RE0LE_1LF---_1RA1LG_0RD1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_786_01 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1LF0LG_1LA0RC_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_786_02 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LG_0LF0LE_1RA0RA_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_786_03 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RG0LD_1RE---_1LF1LC_1RA0LE_1RB0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_786_04 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LC0LE_1RG0LF_---1LE_0LG1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_786_05 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LE_1RF0LG_0LG1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_786_06 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_0RB1LF_1LC0LG_---1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_786_07 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_0RF1LF_0LG0LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_786_08 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_1LA---_1LE0LG_0RF1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_786_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RA0LE_1LC0LF_1LG1LE_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_786_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LA0LE_1RA0LF_0LG1LE_1RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_786_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LE0LF_0RE1LB_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_786_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RA0LE_1LB0LF_---1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_786_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RD0LE_1LC0LF_1LG1LE_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_786_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RD0LE_1LG0LF_1LB1LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_786_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RD1LD_0LE0LF_1RE1RA_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_786_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_0LE1LF_0LF0LG_1RA0RA_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_786_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RF1LD_0LE0LG_1RA---_1RB1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_786_18 : ~halts (TM_from_str "1RB1LA_0RC0LF_1LD0LF_1LE---_1LC0LA_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_786_19 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LA_1LE---_0LF1RB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_786_20 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LA_1RE1LE_1RF0LG_1RC1LF_---1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_786_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LG_1LE---_0LF1LA_0LG1RD_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_786_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RE_1LE0RB_0LF1RD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=1 *)
Lemma bec7_786_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE0LF_1LC0LA_1LG---_1LD0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [0;1] [0;1] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_786_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1RC1LE_0LF0RE_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
