(* BEC7_1521.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1521) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1521_00 : ~halts (TM_from_str "1RB1LA_0LA1RC_1LD0RG_0RE1RD_1LF0RE_0LF1RB_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1RD0LG_0LE1LD_1RF0LE_0RF1LB_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1521_01 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE---_1LF0LG_1RA1RG_1LE0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1521_02 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0LE_1LF1LG_1RA1RC_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1521_03 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0RC_1LF0LG_1LA1LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1521_04 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1LE1LG_0RF0LF_---0LG_1RA0LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1521_05 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RC0LE_1LF0LE_1LA0LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1521_06 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RD1LE_1LF0LE_1RA0LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1521_07 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RD1LD_0LE0LF_1RA1LF_1LG0LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1521_08 : ~halts (TM_from_str "1RB1LA_0LC0RB_1LG0LD_0LE0RF_1RF1LD_1LA---_0RD0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1521_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LE_1LF0LG_1RA1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1521_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_0RB---_1LG0LG_0RA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1521_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0RC_1RA0LF_1LG1LE_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1521_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LE0LF_1RA0LC_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1521_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LE0LG_0RF1LG_---1LB_1RA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1521_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RA0LE_1RA0LF_1LG1LE_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1521_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RC0LE_1LA0LF_1LG1LE_0LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1521_16 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LF_---1RC_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1521_17 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RF1LD_0LE0LG_1RF---_1RB1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1521_18 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RC_1LE1LG_0LG1LF_0LE---_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1521_19 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE0RB_0LF0RF_1RC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1521_20 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE1LB_0LF0LE_1RC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1521_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RC_1LE1LA_0LF0RA_1RC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1521_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0LG_---0LF_1RC0LG_1LA1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1521_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1RG_---0LF_1RC1LF_1LF0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1521_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1LG_0RE---_1RA0LF_1LG1LE_0LE1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.
