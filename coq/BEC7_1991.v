(* BEC7_1991.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1991) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1991_00 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0LG_1RC1LE_0LF1RA_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1991_01 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD0RC_1LE---_0LF1LE_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1991_02 : ~halts (TM_from_str "1RB1LA_0RC0RB_0LD1LA_1LE0RB_0LF1RA_1RC0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1991_03 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE0LF_1RC1LE_1LG0RB_---0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1991_04 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_0LE1LF_1RC1LE_0RF0LG_0RB---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1991_05 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD0LA_1LE1LF_0RE0LF_1RC0LG_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1991_06 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0LA1LE_0LF0LG_0LA1LF_---1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1991_07 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0LA1LE_0LF0LG_0LA1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1991_08 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0LD0LE_1RE1LF_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1991_09 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0LE0LG_1RB0LF_1RG---_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1991_10 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_0RE1LF_0LA1LE_0LE1LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1991_11 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1LE0LF_0RF1RF_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1991_12 : ~halts (TM_from_str "1RB1LA_0RC0RB_1LD1RC_1RE0LF_1LG1LF_0LE1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1991_13 : ~halts (TM_from_str "1RB1LA_0RC0RB_1RD0LF_0LE1RF_1LA1LC_1LG1RD_---0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1991_14 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LC0LA_1LD0LE_1LF---_1RG1LF_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1991_15 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LD0LA_1LC0LE_1LF---_1RG1LF_1LB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1991_16 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LD0LA_1LC1LE_0LF---_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1991_17 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD0LA_1LC1LG_1RF0LE_0RF0RC_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1991_18 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RG0RD_1RE1RD_1LF0RE_0LF0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA1LC_1LG0LD_1LE1LD_1RF0LE_0RF0RA_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1991_19 : ~halts (TM_from_str "1RB1LA_1LC0RB_0RC1RD_1LE0LA_1RC1LF_0LG1LE_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1991_20 : ~halts (TM_from_str "1RB1LA_1LC0RC_1LD1RC_1RA1RE_1LF0RE_0LF1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_1RD1LC_1LA1LE_1RF0LE_0RF1RG_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1991_21 : ~halts (TM_from_str "1RB1LA_1LC1RF_0RD1RC_1LE1RD_0LA0LE_---0RG_0RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LF_0LD1LC_1RE1LD_0RA0RE_---0LG_0LD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1991_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LF0RE_1RB1LE_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1991_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1RD_0LE1RF_0LG1LD_---1LA_1RB1LE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1991_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RD_1RC1LE_0LF0RE_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
