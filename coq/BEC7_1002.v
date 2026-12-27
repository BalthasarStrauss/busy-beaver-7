(* BEC7_1002.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1002) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1002_00 : ~halts (TM_from_str "1RB0RA_0LC1LG_1LD1LB_0LE0LD_0LF1LD_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1002_01 : ~halts (TM_from_str "1RB0RA_0LC1RA_0LG1LD_1LE1LG_1LF---_0RB0LF_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1002_02 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_0RD1LE_1RB0LF_1LC0LG_---0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1002_03 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_0RE1LG_---1LF_1RB0LD_0RG0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1002_04 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_---0LF_0LG0LF_1RF1LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1002_05 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_0LF0LE_1RG---_0LG1LB") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1002_06 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_1LC1LC_0RB0LF_0LG0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1002_07 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LE0LD_0LE---_1RF1LG_1RG0RA_1LE0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1002_08 : ~halts (TM_from_str "1RB0RA_0LC1RG_1LE1LD_0LE0LE_1LF0LC_1RA1LE_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_1002_09 : ~halts (TM_from_str "1RB0RA_0LC1RG_1RD1LB_1LE1LD_1RF0LE_0LD1RA_---1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1002_10 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LD_1LG0LF_1RC0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1002_11 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1RA_1RC0LE_1LG1LF_0LD0LC_1LD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1002_12 : ~halts (TM_from_str "1RB0RA_0RC0LE_0LD0LF_1LB1LE_1RC0LG_1RA1LF_---1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1002_13 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LD0LA_1LE---_1RG0LF_0LC1LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1002_14 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD0LB_1LE0LG_1RF1LC_1RA1LF_---1LB") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1002_15 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD0RE_1LE0LG_1LF1LC_1RA1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1002_16 : ~halts (TM_from_str "1RB0RA_0RC1LE_0LD0LE_1LC---_1RF0LB_1RB0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1002_17 : ~halts (TM_from_str "1RB0RA_0RC1RE_0LD0LG_1LE0LC_1RF1LC_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1002_18 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD0RE_1LE0LG_1LF0LC_1RA1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1002_19 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_0RE1LF_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1002_20 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB1LF_1RA1LE_0RG---_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1002_21 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LB---_1RA1LG_0LD0RC_1LE1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1002_22 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LB0LG_1RA1LE_---0LG_1RC0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1002_23 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LF1LD_0LE1LE_0RB1LD_1RA---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1002_24 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RD1LD_0LE1LF_0RB1LE_1LE---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
