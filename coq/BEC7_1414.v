(* BEC7_1414.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1414) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1414_00 : ~halts (TM_from_str "1RB1LA_0LB1RC_1LA0RD_1LD1RE_---1RF_1LG1LD_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RB1LC_1RA0LD_1RD1LE_---1LF_1RG1RD_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1414_01 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0LC_1LF0LG_1RA0RD_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1414_02 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE0LG_1LF1LG_1LA0RC_0RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1414_03 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LE_1LF0LG_1RA1RD_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1414_04 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LG_1LA0LF_1LE1LD_---0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1414_05 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RC0LE_1LF1LG_1RA1RC_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1414_06 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RD1LE_1LF0LE_1LG0RC_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1414_07 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RE0LG_1LA1LF_0LD0LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1414_08 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE1LD_0LE0LF_0LF1LF_1RA0LG_---1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1414_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_1LD0LD_0RE0LE_0LF0RG_1RG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1414_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA0RD_0LE1RD_1LF0LG_1LC0LE_---1LE") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1414_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LG_1LF---_1RF1LG_1LC0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1414_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LG_1RF---_0LD1LG_1RA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1414_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LF_0RF1RE_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1414_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RC0LE_1LC0LF_---1LG_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1414_15 : ~halts (TM_from_str "1RB1LA_0LC0RE_1RD1RC_1LE---_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LE_1LD1LC_1RE---_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1414_16 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RE_1LE1LA_0LF0RC_1RC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1414_17 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LE_1LE---_0LF0LB_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1414_18 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LF_1LE---_0LF1LC_0RG0LG_0LA1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1414_19 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LF_1LE1LG_0RE1LF_0LG---_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1414_20 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RC_1LE1LA_0LG0LF_0RC---_1RB0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1414_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RG_1LE---_0LF0LD_1RA0LG_0LA1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1414_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1LF_---0LF_1RC1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1414_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1LA_0LE---_1LF0RC_1LG0LD_1RA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1414_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RA_1RE1LF_1RF0LE_1RC0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
