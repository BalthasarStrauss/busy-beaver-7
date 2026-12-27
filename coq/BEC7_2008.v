(* BEC7_2008.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2008) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2008_00 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RF1RD_0RE1RA_1LC---_1LG1RF_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LB_0LF1LD_0LE1LA_1RC---_1RG1LF_1RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2008_01 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RG1LD_1RE0LF_1LG1LF_1RA0LE_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2008_02 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LB0LE_1LB0LF_---1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2008_03 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LC0LE_1LC0LF_0LG1RF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2008_04 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LC0LE_1LF0LF_0RG1LE_---1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2008_05 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_0RA---_1LA0LG_1LC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2008_06 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_1RC1LF_0LG0LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2008_07 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RA0LE_1LG0LF_1RC1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2008_08 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LE_1LG0LF_---1LE_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2008_09 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD---_0LA0RD_1RD1LF_1LE0LG_0LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2008_10 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RE_1RE1LG_1LF0LA_1LC0RD_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2008_11 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RA_1LE0LE_0LF0LD_1LA0LG_---0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2008_12 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RC_1RC1LE_0LF0LB_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2008_13 : ~halts (TM_from_str "1RB1LA_0RC0RB_0RD1RF_1LD0LE_0LA1LE_---0RG_0LB0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2008_14 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0RE1RG_1LF1LE_---0LG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2008_15 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0LF_0RF0LD_1LG1RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2008_16 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0LF_1RC0LD_---0LG_0RD1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_2008_17 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0LG_---0LF_1RC1LG_1RF1LF") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2008_18 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0RA_0LD0LF_1LG0RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2008_19 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1LG_1LF0LF_1RC1LF_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2008_20 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1LA_1LE1LF_0LG1RD_1RC0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2008_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0LA1LE_1LF0LG_0RE---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2008_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0LE1LF_0LA1LE_1RC0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2008_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LG_1RG1LF_0RB---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2008_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE1LG_0LF1LE_1LA---_0RC0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
