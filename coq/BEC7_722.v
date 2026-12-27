(* BEC7_722.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 722) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_722_00 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LA_1LD1LE_1RF0LE_0RF1RB_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_722_01 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1LA_0RF1RE_1RF0RC_1RB1RF_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LD_---1RA_0LF1LE_1LF0LC_1LB1LF_1LB0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_722_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE1LD_0LE1LD_1LF---_0RB1LA_1LA0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_722_03 : ~halts (TM_from_str "1RB0LG_1LC1LD_0LF1LA_1RE0LD_0RE0RB_1RB1LF_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_722_04 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RE0LD_1LB0LC_0RA1RF_1LC1RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_0LE0RD_1RB0RC_0LA1LF_1RC1LC_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_722_05 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE0RD_1LF0LF_0LA1LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_722_06 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LD1LE_0LA0LF_0RE1RD_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_722_07 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LD0LG_1LA0RE_1RD0RF_0RE1RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1RD_1RD0RG_1RA0LE_1LD0LF_0LE1LB_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E G G [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_722_08 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD0RD_0LE0RC_1LF---_1LA0LC_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_722_09 : ~halts (TM_from_str "1RB0LG_1RC1RE_0LD0RB_1LA1LD_0LF0RE_1RB---_0LG1RC") c0.
Proof. solve_bec7_vm 1000%N 4%nat D E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_722_10 : ~halts (TM_from_str "1RB0RA_0LB0RC_1LD0LG_1LE---_1LF0LF_1RC1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_722_11 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RC_1LE0LF_1RA1LE_1LD1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_722_12 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1LF_0LE0LD_1RF---_1RA1LG_1LF1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_722_13 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1LE0LD_1RF0LG_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=10 d1=11 *)
Lemma bec7_722_14 : ~halts (TM_from_str "1RB0RA_0LB1LC_1LD1RA_0LE---_1LF0LE_1LG1LF_1RC0LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_722_15 : ~halts (TM_from_str "1RB0RA_0LC0LB_1LE0RD_1RC0LF_1RG1LD_1LB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_722_16 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LF0LD_1RE---_1LF0LC_1RG0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_722_17 : ~halts (TM_from_str "1RB0RA_0LC0RB_1LG1LD_0LE0LF_0LF---_1RC1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_722_18 : ~halts (TM_from_str "1RB0RA_0LC0RC_0LF1LD_0LE0LG_1LF1LB_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_722_19 : ~halts (TM_from_str "1RB0RA_0LC0RE_1RE1LD_1RE1LG_0LF1LB_1RA1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_722_20 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LB1LD_0LE---_1RA1LE_1LG0RB_1LG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_722_21 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RE1RD_0LE---_1RA1LF_1RG1LB_0LD1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_722_22 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1LB_0LF---_0LG---_1RA1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_722_23 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1RE1RB_0LF1LE_0LG---_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_722_24 : ~halts (TM_from_str "1RB0RA_0LC1LF_0LE1LD_0LC0LF_1RA1LG_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
