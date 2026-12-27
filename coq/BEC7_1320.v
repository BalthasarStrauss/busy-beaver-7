(* BEC7_1320.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1320) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1320_00 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_1LA---_1LC0LG_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1320_01 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LG_0LF1LG_1LC---_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1320_02 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LF_1RA0LD_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1320_03 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LA0LE_1LD0LF_---1LG_1LC0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1320_04 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LA0LE_1LF0LG_1LD1RE_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1320_05 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LE0LF_1RA1LB_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1320_06 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RA0LE_1LF0LG_1LC0RC_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1320_07 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RB0LE_1LC0LF_1LG1LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1320_08 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RC0LE_1RA0LF_1LG1LE_1LC---") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1320_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RD0LE_1LG0LF_1LB1LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1320_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LF_0RC1RE_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1320_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_1LE0LD_1RA0LF_1LG1LD_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1320_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_0LC0LF_0LE1RA_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1320_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RG1LD_0LE1LA_0LF0LG_1RA0RA_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1320_14 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LG_1LE1LF_0LF1LA_0LG---_1RD1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1320_15 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RA_1LE---_0LF1RE_1LA0LG_0RC1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1320_16 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RA_1LE---_0LF1RF_1LA0LG_0RC1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1320_17 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE1LA_0LG0LF_0RC---_1RB0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1320_18 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE1LF_0LF1LE_1RC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1320_19 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1RC1LE_0LF0RC_1LD0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1320_20 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RB_1LE---_0LG0LF_0LG1LC_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1320_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RE_1RE1LG_0LF---_0LG1LF_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1320_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_0RC0LG_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1320_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_1RC0LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1320_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0LG_1RF0LF_1RC1LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
