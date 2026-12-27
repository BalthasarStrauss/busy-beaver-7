(* BEC7_1569.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1569) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1569_00 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RE1LG_1LA1LF_0LD0LF_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1569_01 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RG0LD_1RE1LE_1RA0LF_0LE---_0RA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1569_02 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LE_1RA0LF_1LG1LE_1LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1569_03 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_1RC---_0LE0LG_0RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1569_04 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_1RE1LC_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1569_05 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LE_1RA0LF_1LG1LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1569_06 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LF_---1LB_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1569_07 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LB0LE_1RF0LG_0RA1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1569_08 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LE0LF_1RD---_1LC0LG_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1569_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RD0LE_1RA0LF_1LG1LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1569_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RD1LC_0RG1RE_0RF0LA_1LB---_1LG0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1569_11 : ~halts (TM_from_str "1RB1LA_0LC1LE_0LD1LB_1RA1LG_1RF0LE_0RF0RA_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1569_12 : ~halts (TM_from_str "1RB1LA_0LC1LF_1LE0LD_1LB1LG_1RF1LE_1RA0RF_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1569_13 : ~halts (TM_from_str "1RB1LA_0RC0LC_1RD1LE_0LA0RD_1LC0LF_0LC0LG_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1569_14 : ~halts (TM_from_str "1RB1LA_0RC0LE_1LD---_1LA0LA_1RF1LE_0RG0RF_1LC0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1569_15 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RA_1LE0LF_0LG1RD_---1LC_1LA0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1569_16 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LC0LE_1LF---_1LG0LE_0LB0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1569_17 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE---_0LF0LB_1RA0LG_0LC1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1569_18 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE0RA_0LF0LB_1RC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1569_19 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE1LF_0LF0LF_1RC1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1569_20 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RG_1LE---_0LF1LD_1LA1LE_0RC0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1569_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_1LG0RC_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1569_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0LF_1RC0LD_1LG1RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1569_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RB_0LE1RA_1LG1LF_0LD---_1RG1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1569_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0RC1LE_1LF1LG_0LA1LF_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
