(* BEC7_1633.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1633) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1633_00 : ~halts (TM_from_str "1RB1LA_1LC1LE_0LA1LD_1RB0LG_1RF0LE_0RF0RB_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1633_01 : ~halts (TM_from_str "1RB1LA_1LC1LG_0LA1LD_0LE0LG_0RF---_0RF0RB_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1633_02 : ~halts (TM_from_str "1RB1LA_1LC1RD_0RB1RC_1RE0RC_1RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LD_0LB1LC_1LE0LC_1LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1633_03 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RD1RC_1RE---_1LF0RC_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LE_1LD1LC_1LE---_1RF0LC_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1633_04 : ~halts (TM_from_str "1RB1LA_1LC1RG_0RE1RD_0RE1RC_1LF1RE_0LA0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_0LE1LD_0LE1LC_1RF1LE_0RA0RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1633_05 : ~halts (TM_from_str "1RB1LA_1RC0LD_1LA1RB_---1LE_0LF0LD_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1633_06 : ~halts (TM_from_str "1RB1LA_1RC0LE_1LD---_0RG0LA_1RF1LE_0RG0RF_1LC0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1633_07 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD---_0RE1RD_1LF1RG_0LA0LF_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD---_0LE1LD_1RF1LG_0RA0RF_1LE0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1633_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LC1LD_0LE1RE_1LG0LF_1LE0RG_1LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1633_09 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LB_1RD1LE_0LF0LD_1RA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1633_10 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_---1LE_0LF1RB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1633_11 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1LF1LE_0LF0LC_1LA0LG_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1633_12 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RB_1LF1LE_0LF0LC_1LG0LD_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1633_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RD_0LB1LE_0LF1RB_1LA0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1633_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_0LG1LE_0LD1LF_1LB---_0RF1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1633_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1LE1LC_1LA0LF_0RF0LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1633_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LA_1LF1LE_0LF1LA_0LG---_1RB0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1633_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LG_1RA1LE_0LF1LA_0LC---_0LC1RE") c0.
Proof. solve_bec7_vm 1000%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1633_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD1RG_0LE0RF_1LF0LE_1RA1LD_---0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1633_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LC1LD_0LE1LA_0LF---_0LG1RB_1LB1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1633_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LC1LD_0LF1RE_---0LA_1RG1LF_1LD1RE") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1633_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_0RC1LE_0LF1LD_0LG1LD_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1633_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_0RC1LE_0LF1LD_0LG1LD_1RD---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1633_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LE_1LG1LE_0LC0RF_1RB1LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1633_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LF_1RA1LE_0LC0RB_0LG0RA_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B [1;1] [0;0] [1] [1] 5000%N. Qed.
