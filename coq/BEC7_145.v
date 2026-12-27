(* BEC7_145.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 145) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_145_00 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RC_1RD1LE_1RF0RF_0LA1LF_0LB1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_145_01 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RB1LE_0LA0LF_1LB---_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_145_02 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LE0RC_---1LF_0LA1LE_0LB1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_145_03 : ~halts (TM_from_str "1RB0RA_0LC0LD_1LF1LD_0LE0RF_1LC1LG_1RA1LF_0RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=1 *)
Lemma bec7_145_04 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_0LF0RD_0RB1LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat D A B [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_145_05 : ~halts (TM_from_str "1RB0RA_0LC0LG_1RE0LD_0RC0LF_1RA---_1LG1LF_0RB0RD") c0.
Proof. solve_bec7_vm 1000%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_145_06 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1RD_1LE0LC_1RG0LF_1LD---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_145_07 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LE1LD_0LE0LG_1LF0LC_1RA1LF_---1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_145_08 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LE1LD_0LC0LB_1RA1LE_0LG0RE_0LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_145_09 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LG1LD_1RE0LF_---1RF_1LC0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_145_10 : ~halts (TM_from_str "1RB0RA_0LC1LE_0LD1LB_1RA1LC_1LF1LG_0RA---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_145_11 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RG1RD_1LC0LB_1LF1LB_0LD---_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_145_12 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LD1LC_0LE---_1RF0LE_0LG1RA_1LE1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_145_13 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RB1LD_0LE0LF_0LF---_1RC1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_145_14 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_---0LF_1RB0LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_145_15 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LE1LD_0LE0RC_1LF0RG_1RA1LE_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_145_16 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LC_1RC0LD_0RG1RC_---0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_145_17 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LD_1RG0LF_0LD0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_145_18 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LF_1RC0LF_0LD0LB_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_145_19 : ~halts (TM_from_str "1RB0RA_0RC---_1LD1RF_0LD1LE_1RC0LE_0RE0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_145_20 : ~halts (TM_from_str "1RB0RA_0RC0LB_1LD1RB_0LD1LE_1LF0LG_1RA1LF_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_145_21 : ~halts (TM_from_str "1RB0RA_0RC0LC_1LD0LA_1LE---_1LG0LF_0LC0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_145_22 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD0LC_1LE1LB_1LF1LC_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_145_23 : ~halts (TM_from_str "1RB0RA_0RC0RA_0LD1LG_1LE0LC_1LF0LC_1RA1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_145_24 : ~halts (TM_from_str "1RB0RA_1LC0LD_0LE1LD_0LB0RE_1RF0LE_0RF1RG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
