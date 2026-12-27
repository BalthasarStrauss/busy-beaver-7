(* BEC7_059.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 59) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_059_00 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LA0RB_1RC0LG_---1LF_1RG0LD_1LD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_059_01 : ~halts (TM_from_str "1RB1LE_1LC1RA_1RB0LD_0RE0LC_1RF0RG_1RB1RD_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_1LB0RD_0LE0RC_1LF0LG_1LB1LD_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_059_02 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RA_1LE1RD_0RF0LE_0LD1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LA_1RE1LD_0LF0RE_0RD1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_059_03 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RC_0LF0LA_1RF---_1LF0LG_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_059_04 : ~halts (TM_from_str "1RB1LF_0LC1LF_0LD1RC_1LE1LB_1RD---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=11 *)
Lemma bec7_059_05 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LE0RD_0RB0RD_1LF---_0LG0LF_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D B [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_059_06 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LA1LD_0LE0LF_0RB---_1RG0LF_0RG0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_059_07 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LD1RC_0RB0LD_0RF---_1LC0RG_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC1LE_1RD1LC_0LB0RD_0LF---_1RC0LG_1LA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_059_08 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD0RG_0LD0LE_1LE1RA_0LA0LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C G [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_059_09 : ~halts (TM_from_str "1RB1LF_0RC0RB_1RD0LG_1RE---_1LF1RE_0LG0LF_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LB_1LD0RG_1LE---_1RF1LE_0RG0RF_0LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=1 *)
Lemma bec7_059_10 : ~halts (TM_from_str "1RB1LF_1LB1LC_1RD0RC_0RF0RE_---1RC_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RB1RC_1LD0LC_0LF0LE_---1LC_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_059_11 : ~halts (TM_from_str "1RB1LF_1LC0LD_1RA0LD_1RE0LD_0RE0RB_1LA1LG_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=01 d1=1 *)
Lemma bec7_059_12 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RD0LC_0RD1RE_0LA1LB_1LE1LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D E [0;1] [1;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_059_13 : ~halts (TM_from_str "1RB1LF_1LC1LE_1RD1LC_1RE0RD_0LF1LC_0LA1RG_0LB---") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_059_14 : ~halts (TM_from_str "1RB1LF_1RC0RC_0RD1RG_1LE1RD_0LA0LE_---1LA_0LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LC_0LD1LG_1RE1LD_0RA0RE_---1RA_0RF1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E A [0] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_059_15 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RB_---0LE_1LB0LF_1LA0LA_0LC0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_059_16 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD---_1LA0RE_1RD1RE_0LG0LF_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD---_1RA0LE_1LD1LE_0RG0RF_0LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F G [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_059_17 : ~halts (TM_from_str "1RB1LF_1RC1LG_0LD0RC_0LA0RE_1RD0RC_1LG---_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_059_18 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD0RC_0LE1RF_0LG1LA_0LA1LF_---1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_059_19 : ~halts (TM_from_str "1RB1LF_1RC1RA_0RD1RE_0RE---_1LB0RD_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LA_0LD1LE_0LE---_1RB0LD_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_059_20 : ~halts (TM_from_str "1RB1LG_0LB1LC_0LD0RC_1RE1LF_1RC1LE_---0LG_1LE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_059_21 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD1RB_1LE0LB_0LG1LF_0LD---_1LA0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_059_22 : ~halts (TM_from_str "1RB1LG_1LC1RA_0RD0LC_1LB1RE_---1RF_0RG0RC_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LA_0LD0RC_1RB1LE_---1LF_0LG0LC_1RB0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_059_23 : ~halts (TM_from_str "1RB1LG_1RC1LD_0LB1LE_0LG1RC_1RF0LE_0RF0RB_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_059_24 : ~halts (TM_from_str "1RB1RA_0LC0RB_1RE1LD_1LC0LF_1LA0RB_---0LG_1LB1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
