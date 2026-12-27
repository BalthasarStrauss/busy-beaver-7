(* BEC7_670.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 670) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_670_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RA_1LE0LG_0LF0LE_1LA0LD_0RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B C [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_670_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RD_0LE0LF_1RA1LD_1LE0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_670_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1RG_1LE1LC_1RA1LF_1RG---_0RC0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_670_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_0RD0LF_0RE---_1LE0LF_1RG1LF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_670_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_1LG1RC_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_670_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE0RG_1LG0LF_1RC1LF_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_670_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1RC_1LF0LF_1LG1LF_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_670_07 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LG_1LE1LF_---0LF_1RC1LF_1RB1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_670_08 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0RG_0LE0LA_---1LF_1RC1LE_1LC0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_670_09 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RB_0LE1LG_1RF1LF_0LD---_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_670_10 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_0LG1LF_0LG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_670_11 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE1LE_1LF0LF_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_670_12 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0LA_0LE0LA_0LF1RE_0LG1LD_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_670_13 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0RD_1LE0RD_0LG1LF_0LA---_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_670_14 : ~halts (TM_from_str "1RB1LA_1LC0LD_1LF0LD_1RE1LD_0RB0RE_0LD0LG_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_670_15 : ~halts (TM_from_str "1RB1LA_1LC0LF_0LA0LD_1LE1RG_1LF---_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_670_16 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RE1LD_1RA---_1LF0RE_0LG0LC_0LC1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_670_17 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RE1RD_1RG1RC_0RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_1LE1LD_1LG1LC_0LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_670_18 : ~halts (TM_from_str "1RB1LA_1LC1LE_1LG1LD_1LE1RB_1RF0LE_0RF0RB_---0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_670_19 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_0LE---_0RF0LG_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_670_20 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_1LE1RG_1RF---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_670_21 : ~halts (TM_from_str "1RB1LA_1LC1LG_0LA0LD_1LE0RD_1RF---_0RF0RB_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_670_22 : ~halts (TM_from_str "1RB1LA_1LC1LG_1LF0LD_0LE---_0RE0RB_1RA0LA_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_670_23 : ~halts (TM_from_str "1RB1LA_1LC1RG_0RE1RD_0RB1RD_1LF1RE_0LA0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_0LE1LD_0LB1LD_1RF1LE_0RA0RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_670_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LE_0LG1LC_0RE1RF_1LA---_1RF1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
