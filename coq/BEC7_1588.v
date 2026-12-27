(* BEC7_1588.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1588) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1588_00 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_0LE0LF_1RA1LD_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1588_01 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_0LE1LG_---1LF_0LB0LG_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1588_02 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_0LC0LF_1RB1LA_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1588_03 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_0LE1LG_0LF0LE_1RA0RA_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1588_04 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_0LE1RA_0LF0LG_1RA0RA_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1588_05 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_1LB0LA_0LF1RG_1LC0RE_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1588_06 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RG1LD_0LE---_1LF0LG_1LA0RG_1LF1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1588_07 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RG1LD_0LE1RB_1LF0LG_1LA0RD_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_1588_08 : ~halts (TM_from_str "1RB1LA_0LC1RE_0LG1LD_1LA1LF_---1RF_0RA0LC_1RB0RF") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C A (@nil Sym) (@nil Sym) [0;1;1;1] [0;0;1;1] [0;1;1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1588_09 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RE_1RC1LE_0LF1RB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1588_10 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE1RG_0LF1LD_1RA0LC_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1588_11 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RA_1LE1LG_0LF0LE_1LA0LD_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1588_12 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RB_1LE0RF_0LD0LF_0LG---_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1588_13 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RE_1LE---_0LF0LD_1RA0LG_0RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1588_14 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RG_1LE1LF_0LF1LE_1RA0LD_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1588_15 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE0LF_1RC1LE_1LG1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1588_16 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_---1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1588_17 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LG_0LG1LF_1RC1LF_---1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1588_18 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0LG_0RC0LF_1RC1LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1588_19 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1LB_1LG0LF_1RC1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1588_20 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1LF_0LF0LF_1RC0LG_---0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1588_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0RG_1LE---_1LF0LD_1RG1LE_0LB0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1588_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1LA_1LE1LG_1RD0LF_0LG---_1RC0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1588_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1LE_1RD0LE_0LF1LE_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1588_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RA_1RE1LG_0LF1LE_0LG---_1RC0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
