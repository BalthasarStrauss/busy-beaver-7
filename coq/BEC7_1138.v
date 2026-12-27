(* BEC7_1138.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1138) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1138_00 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1LG_1LA0LF_1LE1RB_---0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1138_01 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_0LE1RA_1LF0LG_1RC0LE_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=11 d1=1 *)
Lemma bec7_1138_02 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RE---_1RA1LF_1LG0LF_0LD0LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1138_03 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE0LD_1RE1RF_1RA1LD_1LE0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1138_04 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RE1LD_1RE0LF_0LG1LF_1RA0LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1138_05 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RF0LD_1LE---_1RA0LD_1RG1LB_0LF0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1138_06 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RF0LD_1RE0LG_1LF0LE_1RA1LD_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1138_07 : ~halts (TM_from_str "1RB1LA_0LC0RB_1LF1RD_1LE---_1RA0LF_0RE1LG_1LE0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1138_08 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA0LD_1LB1RE_1LF0LG_1RA0LE_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1138_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_1RA1LF_1LA0LG_---1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1138_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LF_0RC0LD_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1138_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LA0LE_1LF0LG_1LC1LA_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1138_12 : ~halts (TM_from_str "1RB1LA_0LC1RD_0LC1LA_1RE1RG_1LF---_0RG1RF_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC1LD_0RC1RA_1LE1LG_1RF---_0LG1LF_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1138_13 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RA_0LE---_1RF1LD_1LG0LD_1LA0LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1138_14 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RG_1LE---_0LF1LD_1LA0RC_0LA0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1138_15 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LE_1LE---_0LF0RF_1RA0LG_1LD1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1138_16 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LC0RD_1LE1RD_1RF0LF_1LG1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1138_17 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1LF1LE_1RG0LG_---1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1138_18 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0RE1LE_1RC1LF_1LG1LE_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1138_19 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1LG_---0LF_1RC1LF_1RG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1138_20 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0RC_1RE1LG_---0LF_0LG1LF_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1138_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0RG_1LE---_0LF0LD_1LA0RC_0LB0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1138_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RB_0LE1LD_1LG1LF_0LD---_1LA1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1138_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0LE0LE_0RF1LE_1LF1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1138_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RC0LE_0LF1LE_1LA1LG_---1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
