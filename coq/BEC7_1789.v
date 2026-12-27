(* BEC7_1789.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1789) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1789_00 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LG0RE_0LF---_1LC---_1RF1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1789_01 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1RB1LE_0LF1RC_0LG---_0RC1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1789_02 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RA_1LA0LE_0RG1LF_0LG0RF_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1789_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_0LF1LE_0LD1LA_1RB1LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1789_04 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_1LB1LE_0LF1LA_0LG---_0RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1789_05 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_1LF1LE_0LF1LA_0LG---_1RB0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1789_06 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD---_0LE1LA_1LF1LF_1RD0LG_0LF0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1789_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0LB_0LE1RC_1LF1LG_1LA0LD_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1789_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0LE_1LE---_0LF0RA_1LG0LC_1LA0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1789_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD1RB_0LE0RF_1LF0LG_1RA1LD_---0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1789_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD1RB_0LE1LG_1LF0LE_1RA1LD_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1789_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD1RG_0LE0LC_1LF0LD_1LA1LD_---0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1789_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LG1LE_0LG1LF_0RB---_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1789_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1RC1LE_0LG0LF_0RB---_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1789_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1RG1LE_0LG1LF_0LA---_0RC1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1789_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LE_1RG1LE_0LC0RF_0RG1LD_---1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1789_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LA0LE_1LC1RD_1LG0RD_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1789_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1LG0LE_1LC0RA_0LE0RG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1789_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1RA1LE_0LC1LF_0LC0RG_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1789_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LG_1LF0LE_1LC1RC_1LA---_0LC0RF") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1789_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_0LE1LD_1LF0LE_1LA1LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1789_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_1RA1LE_0LF0LC_1LG0LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1789_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RA_1RA1LE_0LF0LF_1LD0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1789_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RB_1RA0LE_1LF1RF_1LD0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1789_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LE0LA_1LE0RF_1LF1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
