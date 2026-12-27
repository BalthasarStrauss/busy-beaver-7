(* BEC7_2108.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2108) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2108_00 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RB0LE_1LC1LF_---0RG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2108_01 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LF_1LC1RE_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2108_02 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RB0LE_1LG0LF_0RC1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2108_03 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RD0LE_1LG0LF_1RC1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2108_04 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_0LE1LG_---1LF_1LC0LG_1LC0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2108_05 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_0LE1LG_---1LF_1RG0LG_1LC0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2108_06 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_1LE0LD_1RA0LF_0LG1LD_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2108_07 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_0LB0LF_1LE0RD_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_2108_08 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_0LE1RB_1LF0LE_1LG0RD_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2108_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_0LE1RB_1LF0LG_1RA0RD_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2108_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_1RB0LF_1RB---_1LA0LG_0RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2108_11 : ~halts (TM_from_str "1RB1LA_0LC0RE_1RD1RC_1RE---_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LE_1LD1LC_1LE---_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2108_12 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE---_0LF0LD_0RG0LG_0LA1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2108_13 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE---_0LF1LD_0RG0LG_0LA1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2108_14 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1RC1LE_0LF1LA_1LD0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2108_15 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LF_1LE---_0LF1LC_1RB0LG_0LA1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2108_16 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RB_1LE---_0LA0LF_0LG---_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2108_17 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RC_1LE0RE_0LF1RB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2108_18 : ~halts (TM_from_str "1RB1LA_0RC0RB_0RD0LE_1LC1LD_1RF1LE_0LA0RG_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2108_19 : ~halts (TM_from_str "1RB1LA_0RC0RB_0RD1LG_1LE1RD_1LF0LG_0LA---_0LF1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2108_20 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE0LF_1RC1LE_1LG0RB_---0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2108_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE0LF_1RC1LE_1LG0RB_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2108_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_---1LG_1RF0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2108_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0LG_0RC0LF_1RC1LF_1RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2108_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0RF_1LG0LF_1RC1LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
