(* BEC7_1496.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1496) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1496_00 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LD_1RG0LF_1RC0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1496_01 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RG_1LE0LC_1LF1LC_1RA1LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1496_02 : ~halts (TM_from_str "1RB0RA_0RC0RC_1LD0LG_1LE1LF_---0LF_1RC1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1496_03 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RF_1RA1LE_1RG---_0LA1RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1496_04 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RG_---1LF_1RA1LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1496_05 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB1RF_1RA1LE_0LF0RG_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1496_06 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LB---_1RA1LE_0RG1LF_0LD0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1496_07 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE1LD_1RC0LB_1RA1LE_0LG0RE_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1496_08 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE0LD_0RB1LD_1LF1LD_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1496_09 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE0LD_0RB1LD_1LF1LD_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1496_10 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RD1LD_0LE1RD_0RB1LF_---1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1496_11 : ~halts (TM_from_str "1RB0RA_1LC0RA_0LE0LD_1LE---_1LF0LC_1RG0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1496_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC1LB_1LB1RF_0LC1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC1RB_1RB1LF_0RC1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1496_13 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC1RG_1RF0RD_0LG---_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC1LG_1LF0LD_0RG---_1LE1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1496_14 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF0LD_1LE1LG_0RF---_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1496_15 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LG1RD_0LE1LD_1LF---_1RA1LF_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1496_16 : ~halts (TM_from_str "1RB0RA_1LC0RC_1LE1LD_0LB0LF_0RF---_1LG0LG_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=10 d1=1 *)
Lemma bec7_1496_17 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RD1LB_0RF1LE_0LB1RF_---0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A B [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1496_18 : ~halts (TM_from_str "1RB0RA_1LC1LG_0RE0LD_0LC1RF_1LB0RD_1RE---_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_0LE0RD_0RC1LF_1RB0LD_1LE---_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1496_19 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LG0RD_1LB1LE_0LF---_0LG0LD_1RD0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1496_20 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RD0LC_1RE1RG_1LG1RF_0RD---_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0LD0RC_1LE1LG_1RG1LF_0LD---_1LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1496_21 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_1LE0RA_0RF1LG_1RD1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_1RE0LA_0LF1RG_1LD1LF_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1496_22 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LD_0RE0LC_1RF0RG_1LD1RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RD_0LE0RC_1LF0LG_1RD1LD_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1496_23 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF1LD_0LE0LB_1LC0LD_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1496_24 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RB1LD_1LE0LF_0LF---_1LG0LD_1LC1LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat G A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.
