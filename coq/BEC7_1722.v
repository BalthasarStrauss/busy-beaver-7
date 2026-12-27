(* BEC7_1722.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1722) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1722_00 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LC1RD_---1LE_0RF1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC0LE_1RC1LD_---1RE_0LF1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1722_01 : ~halts (TM_from_str "1RB1LA_0RC0RG_1LD0LC_1RE1LC_1RF0RE_0LA0RB_0LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1722_02 : ~halts (TM_from_str "1RB1LA_0RC1RC_0LD0RE_1RE---_1RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LC_0RD0LE_1LE---_1LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1722_03 : ~halts (TM_from_str "1RB1LA_0RC1RD_0LC1LA_1LE0RE_0RF1RE_0RG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LD_0RC1RA_1RE0LE_0LF1LE_0LG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1722_04 : ~halts (TM_from_str "1RB1LA_1LA0RC_0LD1RC_1RD1RE_0RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA0LC_0RD1LC_1LD1LE_0LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1722_05 : ~halts (TM_from_str "1RB1LA_1LB1RC_1RG0RD_1RE1RD_1LF0RE_0LF0LA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RB1LC_1LG0LD_1LE1LD_1RF0LE_0RF0RA_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_1722_06 : ~halts (TM_from_str "1RB1LA_1LC0RB_0LC1RD_1RE0RE_1LF0RA_1RC1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LB_0RC1LD_1LE0LE_1RF0LA_1LC1RG_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1722_07 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RF0LD_1LE0RA_1LF0LG_1LA0LD_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1722_08 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RD1RC_0RE1RG_1LF0RE_0LF0LA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LC_1LD1LC_0LE1LG_1RF0LE_0RF0RA_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1722_09 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LD1RC_0RE1RD_1RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LD_1RD1LC_0LE1LD_1LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1722_10 : ~halts (TM_from_str "1RB1LA_1LC1LF_0LA1LD_1LE0LF_1RA---_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1722_11 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RF0RD_1LA0LD_0RC0RG_1LD1RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LE_1LF0LD_1RA0RD_0LC0LG_1RD1LF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1722_12 : ~halts (TM_from_str "1RB1LA_1LC1RG_1RD1RC_1LD1RE_1LF0RE_0LF0LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_1LD1LC_1RD1LE_1RF0LE_0RF0RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1722_13 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0LG_1LF1LE_0LD0LE_1RA1LC_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1722_14 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD0RE_1LE1LC_1LF1RC_1LG---_1LA0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1722_15 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1LE_0LG1LC_0LF1RA_1LB---_1RB1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1722_16 : ~halts (TM_from_str "1RB1LA_1RC0RB_0LD1RC_1LE0RC_0LF1LA_0LG---_1RB1LF") c0.
Proof. solve_bec7_vm 1000%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1722_17 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RA_0LE---_1LF0LE_1LA1LG_0LE0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1722_18 : ~halts (TM_from_str "1RB1LA_1RC0RB_0RD0RC_1LD0LE_1LF1LA_1LF0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1722_19 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LG1LE_0LF1LB_0RC1LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1722_20 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LA_1LG1LE_1RD0LF_0RC1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1722_21 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LE_1RA1LE_0LC0RF_1RG1LD_---0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1722_22 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RC_0LE0RC_1LF0RF_1LF0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1722_23 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RF_1RA1LE_0LG0RC_---1RC_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1722_24 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RE_0RC1LD_1RC0LF_1LG1LE_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat A B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
