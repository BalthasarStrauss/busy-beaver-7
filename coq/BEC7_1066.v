(* BEC7_1066.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1066) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1066_00 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RF1LE_---0LA_0LA0RB_0RD1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1066_01 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RC_1RF1LE_1RC0LA_0LD0RF_---1LA") c0.
Proof. solve_bec7_vm 1000%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1066_02 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RC_0LD1LE_0LA1LF_0RF0RD_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1066_03 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RF_1LE0LD_1LF0LG_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1066_04 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RF_1LE0LD_1LF1LG_1RA1LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=01 *)
Lemma bec7_1066_05 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1LF_0LE---_1RA1LD_1RF1LG_1LF1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1066_06 : ~halts (TM_from_str "1RB0RA_0LC0RA_0RD1LD_0LE1LF_1RA1RC_1LE0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1066_07 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RF1LD_0LE0LG_0LB0LE_1RA1LF_---1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1066_08 : ~halts (TM_from_str "1RB0RA_0LC0RB_1LF1LD_1LE---_0LB0LG_1RA1LG_1LF0LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1066_09 : ~halts (TM_from_str "1RB0RA_0LC0RG_1LE1LD_0LC0LD_1RF---_1RA1LF_0LG0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1066_10 : ~halts (TM_from_str "1RB0RA_0LC1LG_1RE1RD_0LE---_1RA1LF_1RG1LB_0LD1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1066_11 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_1LB0LF_0LE0LG_---1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1066_12 : ~halts (TM_from_str "1RB0RA_0LC1RD_1RA1LD_1LE1LF_0LB---_0LG1LD_1RC1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1066_13 : ~halts (TM_from_str "1RB0RA_0LC1RF_0LE1LD_0LC0RE_0RF1LC_0LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1066_14 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LC_1RF0LC_1RA1LF_0LG0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1066_15 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RG_1LE---_1LG1LF_1RE0LB_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1066_16 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD1RC_1LE0RG_1LG1LF_0LB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1066_17 : ~halts (TM_from_str "1RB0RA_0RC0RA_0LD0RC_1LE---_1LF0LC_1LG0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1066_18 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD0RE_1LE0LG_1RF1LC_1RA1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1066_19 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LE_1RG---_0LA1RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1066_20 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_0RF---_1RG1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1066_21 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LC1LG_1RF---_1RA1LF_0RB1LD") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1066_22 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LG0LD_1LE0LE_0RB1LE_1RA1LF_1LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1066_23 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LG1RD_0RC0LE_---1LF_0LB0RD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1066_24 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE0LD_1RC---_1LF0LB_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.
