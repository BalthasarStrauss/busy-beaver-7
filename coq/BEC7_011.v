(* BEC7_011.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 11) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_011_00 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD1RC_1LE0LD_0RB0RF_0RA0LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD1LC_1RE0RD_0LB0LF_0LA0RC_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_011_01 : ~halts (TM_from_str "1RB1LA_0LA1RC_1LD0RD_---1RE_0RF1RE_1LG0RF_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1RD0LD_---1LE_0LF1LE_1RG0LF_0RG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_011_02 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LF_0LF0LE_1RA1RG_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_011_03 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RD1LE_1LF0LE_1RA1LG_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_011_04 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE1LD_1LE0LG_1LF1LG_0RD---_1RA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_011_05 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LG_1LF1LG_1RC---_1RA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_011_06 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LF_1LG1LF_1RA0LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_011_07 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_1LE0LG_1LA0LF_0LC1LD_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_011_08 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE---_0LF0LD_1RB0LG_0LA1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_011_09 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RG_1LE---_0LF1LC_1RA0LG_0LA1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_011_10 : ~halts (TM_from_str "1RB1LA_0RC0RB_0RD0RF_1LD0LE_0LA1LE_---0RG_0LE0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_011_11 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LC1LD_1RE1RF_0LD1RD_1LA1LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_011_12 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE0LF_1RC1LE_---1RG_1RF1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_011_13 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE0LF_1RC1LE_1LA1LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_011_14 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_---1RG_1RE0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_011_15 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0LB_1LG0LF_1RC1LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_011_16 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LG_0RC1LF_1RC---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_011_17 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE1LE_0RC0LF_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_011_18 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD1RC_1LE0LG_0LF0LD_1LA---_0LF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_011_19 : ~halts (TM_from_str "1RB1LA_0RC1RE_0LD---_0LA0LD_1LF0RF_0RG1RF_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LE_0RD---_0RA0RD_1RF0LF_0LG1LF_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_011_20 : ~halts (TM_from_str "1RB1LA_1LC0LE_1LG0LD_1RE---_1RF1LE_0RB0RF_0LF0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_011_21 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LA1LD_1LE0RA_1RD---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_011_22 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LA1LD_1LE0RB_1RA---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_011_23 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RD0LD_1LE0LE_0LF0RC_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_011_24 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LC1LA_0RG1RE_1LC0RF_0RE1RF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LD_0RC1RA_0LG1LE_1RC0LF_0LE1LF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.
