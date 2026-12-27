(* BEC7_1610.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1610) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1610_00 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RD1LD_0LE0LF_1RA1LF_1LG0LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1610_01 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RF1RD_0RE1RA_1RF---_1LG1RF_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LB_0LF1LD_0LE1LA_1LF---_1RG1LF_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1610_02 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_0LC1LF_1RA0LG_---1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1610_03 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LG_0RF---_0LC1LG_1LC0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1610_04 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LE_1LA0LF_0LG1LE_1LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1610_05 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LF_0RF1LF_0LG0LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1610_06 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LF_1RC1LF_1LG0LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1610_07 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LG_---1LF_1LA0LE_1LB0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1610_08 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LA0LE_1LF0LG_1LC0RB_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1610_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LE0LF_1RE0LB_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1610_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LE_1LG0LF_1RC1LE_0RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1610_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LF_1LC1LA_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1610_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_0LE1LG_---1LF_0LC0LG_1LC0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1610_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_0LE1LG_---1LF_1LG0LG_1LC0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1610_14 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LF_1LE1LG_0LG0LF_0RD---_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1610_15 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RA_1LE1LG_0LF1RE_1LA0LD_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1610_16 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RE_1LE1LF_0LF1RA_0LG---_1RB1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1610_17 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LF_1LE---_0RC0LD_0LG1LG_1RA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1610_18 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LG_1LE1LA_0LF1RD_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1610_19 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RA_1LD0LE_1LF1LG_1RG---_0LG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1610_20 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RC_1RC1LE_0LF0LD_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1610_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE0LF_1RC1LE_---1RG_1LG1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1610_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE0LF_1RC1LE_1LG0RB_---1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1610_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE0RF_1RC1LE_1LG1LF_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1610_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_0LA1LG_1RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
