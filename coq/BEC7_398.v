(* BEC7_398.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 398) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_398_00 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RC0LE_1LF1LG_1RA0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_398_01 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_0LE1LF_0LF0LG_1RA0RA_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_398_02 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_1LB0LF_1RB---_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_398_03 : ~halts (TM_from_str "1RB1LA_0LC1RD_0LC1LA_1LE0RG_0RF1RE_1LC0RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC1LD_0RC1RA_1RE0LG_0LF1LE_1RC0LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_398_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LA_1LE1RA_1LG0LF_1RC1LF_---1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_398_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RA_0LE---_1RF1LD_1LG0LB_1RA0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_398_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE0RA_0LF0RF_1RC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_398_07 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LE_1LC0LE_0LF0LA_1RA1LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_398_08 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LE_1LE1LG_0LG0LF_1LB---_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_398_09 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RC_1LE0LA_0LF1RA_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_398_10 : ~halts (TM_from_str "1RB1LA_0RC0RB_0RD1LG_1LE1RD_1LF0LC_0LA---_0LF1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_398_11 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE0LF_1RC1LE_---1LG_1RA---") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_398_12 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_1LG0RB_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_398_13 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_1LG0RC_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_398_14 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LG_1LF0RE_0LG---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_398_15 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LG_1LF1RE_---0LG_1RC1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_398_16 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1RF_1RC1LE_---1LG_1RA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_398_17 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0LE_1LA0LF_1RC1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_398_18 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0LF_0RF0LD_1LA1RG_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_398_19 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1LE_0RG0LF_1RC1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_398_20 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LF_0LE1LG_1RC1LE_1RB1LA_---1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_398_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0RE_0RE0LF_1LC1RC_1LG---_0LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_398_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1LA_0LE---_1LG1RF_1LA0LE_1LF0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_398_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RB_0LE---_1LG1LF_0LD---_1LA0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_398_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LE_0LF1LE_1LG---_0RA1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.
