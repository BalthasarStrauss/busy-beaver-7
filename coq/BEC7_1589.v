(* BEC7_1589.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1589) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1589_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_1LG0RC_0LA1LF_---1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1589_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_1RC1RE_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1589_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LG_0LF0LF_1RG---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1589_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE0LG_1LA1LF_---1LG_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1589_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE1LG_---1LF_0LA1LF_1LF0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1589_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RG_1LE---_0LF0LD_1LA1RG_0LG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1589_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0LG_1LE1RC_1LF1LE_---0LA_0LA1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1589_07 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD1RB_0LE0LF_0RC1LD_1LA1LG_1RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1589_08 : ~halts (TM_from_str "1RB1LA_0RC1RF_0RD1RC_1LE1RD_0LA0LE_1RG0RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LF_0LD1LC_1RE1LD_0RA0RE_1LG0LC_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1589_09 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_0RE1RG_0LE1LF_---0LA_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA0LC_1LD1LC_0LE1LG_0RE1RF_---0RA_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1589_10 : ~halts (TM_from_str "1RB1LA_1LC0LD_1LF0RB_1RE1LD_0RB0RE_---0LG_1RG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1589_11 : ~halts (TM_from_str "1RB1LA_1LC0LD_1LG0LD_1LE1RF_1RF1LE_0RB0RF_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1589_12 : ~halts (TM_from_str "1RB1LA_1LC0LE_0LA1LD_0LE0LG_1RF1LE_0RB0RF_---1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1589_13 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LA1LD_1LE1LG_0RA---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1589_14 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RC0LD_1RA1LE_1LD0LF_0RF1LG_1RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1589_15 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RD1LD_1LE0LG_0RF0LC_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1589_16 : ~halts (TM_from_str "1RB1LA_1LC0RF_1RD1RC_1LE0RD_0LE0LA_1RG1LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LF_1LD1LC_1RE0LD_0RE0RA_1LG1RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1589_17 : ~halts (TM_from_str "1RB1LA_1LC1LE_0LA1LD_0RA0LG_1RF0LE_0RF0RB_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1589_18 : ~halts (TM_from_str "1RB1LA_1LC1LE_1LD1RC_1LG0LA_1RF0LE_0RF0RB_---1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1589_19 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LD1LB_1RE0LG_0RE0RB_1RE0LF_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1589_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1LA_0LF0RG_1RD1LE_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1589_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LG0RE_1LG1LF_0RA---_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1589_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LB_---1LE_0LF1LE_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1589_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_1LF1LE_0LF1RB_1LG0LD_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1589_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RC_1LA1LE_0LF1RC_0LG---_1RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
