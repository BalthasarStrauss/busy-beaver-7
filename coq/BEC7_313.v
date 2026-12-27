(* BEC7_313.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 313) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_313_00 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LE_1LF0LG_1LA0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_313_01 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0LE0LF_0LF1LF_1RA0LG_---1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_313_02 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RA0LE_1LC0LF_0LG1LE_1RE---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_313_03 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_0RE0LF_---1LF_1LG0LE_1RA1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_313_04 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1LA0LE_1LF0LG_1LD0RB_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_313_05 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RA1LD_1RE0LF_1RC1LF_0LG0LE_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_313_06 : ~halts (TM_from_str "1RB1LA_0LC0RB_1RF1LD_1LE0LG_1RB---_1RB1LG_1RA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_313_07 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LE_1LC1LA_1RA0LF_1RC1LG_---0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_313_08 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE0RB_0LF0LE_1RC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_313_09 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LG_1LE---_0LF0LD_1RA0LG_0LF1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_313_10 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RA_1LE0LE_0LF0LD_1LA1LG_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_313_11 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RB_1LE0LG_1LF1LC_1RA0RD_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_313_12 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_1RD0LG_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_313_13 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0RE---_0RG1LF_1LE0LG_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_313_14 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0LG_0RC0LF_1RC1LF_1RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_313_15 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1LG_0LB0LF_1RC1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_313_16 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1RF_---0LF_1RC1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_313_17 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LG_1LE1RF_0LG1RF_---0LA_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_313_18 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RB_0LE---_1LG1LF_0LD1LD_1LA1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_313_19 : ~halts (TM_from_str "1RB1LA_1LA0RC_0RD1RC_1RE1RG_1LF1RE_0LA0LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA0LC_0LD1LC_1LE1LG_1RF1LE_0RA0RF_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_313_20 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RE0LD_0LC0RB_1RF0RG_1LD---_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1LE0RD_0RC0LB_1LF0LG_1RD---_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_313_21 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RC1RD_0LD1LE_0LF0RE_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_313_22 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RF1LD_0LE0RF_1RA0LG_0LC1RF_---1LE") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_313_23 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RF1LD_1RC0LE_1RA0LG_0LC1RF_---1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_313_24 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LF0LD_1RE0LG_0RE0RF_1LB0LA_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.
