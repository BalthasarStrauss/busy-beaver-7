(* BEC7_1480.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1480) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1480_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RC_1LE1LF_0LF0LD_1RA0LG_---1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1480_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RE_1RE0LG_1LF0LA_1LC1LD_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1480_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RG_1LE---_0LF0LD_1RA0LG_0LB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1480_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RC_1LE0LG_0LF1LA_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1480_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RC_1LE0RE_0LA0LF_0LG---_1RE1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1480_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RC_1LE0RE_0LF0RC_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1480_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RC_1LE0RE_0LF0RD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1480_07 : ~halts (TM_from_str "1RB1LA_0RC0RB_0RD0RC_0LE0LA_1RF0LG_0LF1LD_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1480_08 : ~halts (TM_from_str "1RB1LA_0RC0RB_0RD1LD_0RE---_1LE0LF_1RG1LF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1480_09 : ~halts (TM_from_str "1RB1LA_0RC0RB_0RD1RG_0LE1RC_1LF---_0LA1LG_0LF0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B C [0] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1480_10 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_0LB1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1480_11 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1RF_0LG1LF_1RC1LF_---1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1480_12 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0RD1LE_0LF1LG_1RC1LF_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1480_13 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE---_1RC1LF_1LG0LG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1480_14 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1LD_1RG0LF_1RC0LG_---1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1480_15 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1LA_1LE1LG_0LF0RB_0LG---_1RC0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1480_16 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RB_0LE---_1LG1LF_1RE0LD_1LA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1480_17 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_0LG0RF_0LA1LF_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1480_18 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_0LG1LF_0LA1LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1480_19 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_1RC1LE_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1480_20 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE1LE_0LA0LF_0LG1LF_1RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1480_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE0LE_0LG1LF_0LA1LF_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1480_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE0LF_0LA1LE_0LG1LE_---1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1480_23 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD---_1LD1RE_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD---_1RD1LE_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1480_24 : ~halts (TM_from_str "1RB1LA_0RC1RD_0LC1LA_1RE0RG_0RF1RE_1LC0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LD_0RC1RA_1LE0LG_0LF1LE_1RC0LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
