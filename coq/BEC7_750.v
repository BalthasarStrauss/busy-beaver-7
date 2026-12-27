(* BEC7_750.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 750) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_750_00 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LG_1RF---_1RC1LG_1LC0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_750_01 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0RC_1LF0LG_1LC1LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_750_02 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LF_---0RC_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_750_03 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LB0LE_0RF0LG_0LC1LC_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_750_04 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LB0LE_1RA0LF_0LG0RF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_750_05 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RA0LE_1LF0LG_1LC1RC_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_750_06 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RC0LE_1LF0LG_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_750_07 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LF_---1RC_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_750_08 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LF_1LG1LF_1RA0LE_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_750_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_1LE0LG_1RA0LF_0RC1LD_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_750_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RD1LC_0RG1RE_1RF0LA_1RC---_1LG0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_750_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RD1LD_1RB0LE_1LA0LF_1LG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_750_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_0LE---_1LF0LG_1RA0RG_1LF1RB") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_750_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_0LE1RB_1LF0LG_1LA0RD_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_750_14 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_1LC0LF_1RB0LD_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_750_15 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_1LC0LF_1RB1RE_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_750_16 : ~halts (TM_from_str "1RB1LA_0LC1RD_---1LA_1LE0RE_1RF1RE_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC1LD_---1RA_1RE0LE_1LF1LE_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_750_17 : ~halts (TM_from_str "1RB1LA_0LC1RD_0RE1LA_1RE0LF_1LA0RC_1LD1LG_---1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_750_18 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RC_1LE1LG_0LG1LF_0RG---_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_750_19 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RG_1LE---_0LF1LD_1RG1LE_0LA0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_750_20 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE1LB_0LF0LD_1RC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_750_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1RC1LE_0LF1RB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_750_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LE_1LE1LG_0LG1LF_0RC---_1RA0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_750_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LG_1LE1LE_0LF1LA_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_750_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RC_1LE0RE_0LF0RA_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.
