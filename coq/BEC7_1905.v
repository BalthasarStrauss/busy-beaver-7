(* BEC7_1905.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1905) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1905_00 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1RC0LE_1LF1LG_1RA0LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1905_01 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA0LD_1LE1RD_0LB0LF_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1905_02 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LB0LE_1RA0LF_---1RG_0LG1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1905_03 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RA0LE_1LG0LF_1RF1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1905_04 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LA0LE_1RA0LF_1LG1LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1905_05 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LE0LF_0RE0RB_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1905_06 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LF_0RB1LF_1LG0LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1905_07 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LF_1LA0RE_1LC0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1905_08 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LF_1RB1RD_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1905_09 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_1LC1LE_---0LF_1LG1LD_1LB0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1905_10 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1RD_1LE0LG_1LC0LF_0LC1LD_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1905_11 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RD1LD_1RB0LE_1LA0LF_0LG1LE_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1905_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_1LB0LG_1LF1LG_---0RD_1RA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1905_13 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RE1LD_1LC0RE_1LG1RF_---0LA_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1905_14 : ~halts (TM_from_str "1RB1LA_0LC1RD_1LA0LC_0RE0RG_1RF---_1LC1RF_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RC1LD_1RA0RC_0LE0LG_1LF---_1RC1LF_0RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1905_15 : ~halts (TM_from_str "1RB1LA_0LC1RE_1LA0RD_0RC1LA_1RC0LF_1LE1LG_---1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1905_16 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LA_1LE1RD_0LF1RA_0LG---_1RC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1905_17 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RC_1LE1LF_0LF0LB_1RA0LG_---1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1905_18 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE0LF_0LF0RD_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1905_19 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE0RA_0LF0LD_1RC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1905_20 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE0LF_1RC1LE_1LG1RF_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1905_21 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LG_1RC1LF_0RF1LE_---1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1905_22 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1RE_1LG1LF_1RC1LF_---1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1905_23 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0RE1LG_0LF1LE_1RC1LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1905_24 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0LE_0RG0LF_1RC1LF_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
