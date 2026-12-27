(* BEC7_413.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 413) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_413_00 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD1LC_1LE1RB_0RF---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_413_01 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD0LB_1LE0LA_1RF---_0RB1RF_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_413_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RA1LD_1LE1LB_0LF---_0RB1RA_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_413_03 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LF1LD_0LE---_1LB0LE_1RG1LF_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_413_04 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RC_1LE0LD_1RF0LE_0RG0RA_1RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LC_1RE0RD_1LF0RE_0LG0LA_1LG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_413_05 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LG1LF_0RA---_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_413_06 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RF1LE_0LA0LF_1RC---_0LB1LB") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_413_07 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RB1LE_0LA0LF_1LA1RE_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_413_08 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE0RD_1LF---_0LA1LD_1RC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_413_09 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_1RE1LA_0LE1LF_1LE0LA_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_413_10 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD---_1LA1LD_0LC0RF_0RE0RE_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_413_11 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RG_1LE0LD_1LF0RB_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_413_12 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1LE0LG_1LF0RB_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_413_13 : ~halts (TM_from_str "1RB0RA_0LC0LD_0RD1LB_0LE0RF_1LF1LG_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_413_14 : ~halts (TM_from_str "1RB0RA_0LC0LD_1RE1LD_0LB0RG_1LF---_1RG1LE_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_413_15 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LE0LD_1RA1LB_0LF1LE_1RD---_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_413_16 : ~halts (TM_from_str "1RB0RA_0LC1LE_0LD1LB_1RA1LF_1RA1LE_0LD1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_413_17 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LE1LD_0LE---_0RB0LC_1RG1RA_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_413_18 : ~halts (TM_from_str "1RB0RA_0LC1LG_0RD1LD_0LE0LF_0LF---_1RA1LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_413_19 : ~halts (TM_from_str "1RB0RA_0LC1LG_1LD0RB_0LE0RF_0LF---_1RA1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_413_20 : ~halts (TM_from_str "1RB0RA_0LC1RA_0LG1LD_1RE1LE_1LF1LD_0RB0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=10 *)
Lemma bec7_413_21 : ~halts (TM_from_str "1RB0RA_0LC1RA_0RB1LD_1LE0LF_0LF0LD_1LC1LG_1LF---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A B [0] [1] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_413_22 : ~halts (TM_from_str "1RB0RA_0LC1RA_1RB1LD_1LE0LG_1LF---_1LC1LC_1LD0LD") c0.
Proof. solve_bec7_vm 1000%N 0%nat D A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_413_23 : ~halts (TM_from_str "1RB0RA_0LC1RA_1RF1LD_0LE0LG_1LC0LA_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_413_24 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LC_1RC0LD_1RG1LG_---1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.
