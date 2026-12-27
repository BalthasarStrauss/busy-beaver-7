(* BEC7_2024.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2024) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2024_00 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RE---_1LA1LF_1LG0LF_0LD0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2024_01 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RF1LD_1LE1LF_1RA0LG_0LE0RB_---1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2024_02 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_0RC---_1RA0LG_1LD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2024_03 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RA0LE_1LA0LF_1LG1LE_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_2024_04 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RB0LE_1LC0LF_---1LG_1RA0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2024_05 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RB0LE_1LD0LF_---1LG_1LC0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2024_06 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LE_1LG0LF_1RC1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2024_07 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RC0LE_1LF1LG_0LD0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2024_08 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LF_1RA1RE_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2024_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_0LE1LG_0LF0LE_1RA0RA_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2024_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RF1RD_1RE1RA_1RC---_1LG0RF_0LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC0LB_1LF1LD_1LE1LA_1LC---_1RG0LF_0RG1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_2024_11 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LG_1LE1LF_0LF1RA_0LG---_1RD1RC") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2024_12 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RE_1LE1LF_0LF1LB_1LA0LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2024_13 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE1LF_0LF1RB_1LA0LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2024_14 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LE_1RC1LE_0LF0LD_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2024_15 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RA_1LE---_0LF0LE_1LA0LG_0LD1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=10 d1=1 *)
Lemma bec7_2024_16 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RB_1LE1LA_0LD0LF_0LG---_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B C [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2024_17 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RC_1LE1LA_0LF0RE_1RC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2024_18 : ~halts (TM_from_str "1RB1LA_0RC0RB_0RD1RG_1RE---_0LF0LA_1RC1LF_1LG1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2024_19 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LC0RD_1LE1RD_1LF0LF_1LG1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2024_20 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_---1LG_1RG0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2024_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LG_1RF1LE_1LD0LA_---1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_2024_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1RF_1RC1LE_---1LG_1LA0LF") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2024_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0RB_1LG0LF_1RC1LF_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2024_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1RG_---0LF_1RC1LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
