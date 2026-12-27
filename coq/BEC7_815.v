(* BEC7_815.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 815) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_815_00 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD0RC_0LD1RE_0LF1RA_1RF1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LG_1RD0LC_0RD1LE_0RF1LA_1LF1RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_815_01 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LE_0RF1RG_0LE---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_815_02 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RD1LB_1RG0LE_1RA1LE_1LC0RD_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_815_03 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE0LD_0RB1LD_0LF1RC_1RA---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_815_04 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE1LD_0LB---_0RD1LF_1RA1LF_0LE0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_815_05 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF1LD_0LE---_0RB1LE_---1LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_815_06 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE0LD_1RA1LD_0LG0LF_1LF0LD_1RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_815_07 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF0LD_1LE1RB_1LC---_1RA1LC_1LG0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_815_08 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RD0LC_1LE1LF_1LB0LE_1RA1LF_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_815_09 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RE0LD_1LB0LG_1RA1LE_1RC1RA_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_815_10 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LE0LF_1RA1LC_1LB1LG_1RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_815_11 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LE0LG_1LF1LC_0RB---_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_815_12 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LE0LG_1RF1LC_---1LB_0LE1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_815_13 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LF1LD_0LE0LG_1LF---_0RD1LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_815_14 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LD1LC_1RA1LG_---1RF_1RB0LD_1LD1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_815_15 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LA0LD_1LB0LG_1RB0RF_0LC0RC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LE_1RA0RD_1RB0RG_1LB0LF_0RC0LC_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_815_16 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LB_1RA1LC_0RF0RB_0RG0LC_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_815_17 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE0LD_1LB---_0RF1LD_0LG1LA_0LB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_815_18 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE0LD_1LE1LF_1RA1LC_0LC0LG_---0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_815_19 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LF0LD_1LE0RB_1RD---_1RA0LC_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_815_20 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA1LD_1LE---_0LF0LG_0LG1LF_1RC1RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_815_21 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RD0LC_1LE1RF_1LB0LE_1RA1LF_---0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_815_22 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD0RA_0LB0LE_1RD1LF_0LG---_1LB0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_815_23 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD0RA_1LG0LE_0RC1LF_0LC---_1LB0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_815_24 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD0RA_0LF0LE_0LG1LC_0RA---_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
