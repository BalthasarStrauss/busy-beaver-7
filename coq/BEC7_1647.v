(* BEC7_1647.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1647) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1647_00 : ~halts (TM_from_str "1RB0RA_0LC1LG_0LF1LD_0LE0RF_0RB---_1RA1LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1647_01 : ~halts (TM_from_str "1RB0RA_0LC1LG_0LG1LD_0LE0LG_0LF---_0RC1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1647_02 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_0LC0LF_1RA1LE_---0LG_0RD1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1647_03 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_1LE1LD_1RB1LF_0LG0LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1647_04 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LE1LD_0LC0LB_1RA1LE_0LG0RE_---0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1647_05 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LE1LD_0LE0LE_1LF0RG_1RA1LE_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1647_06 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LC_1RC0LD_1RC0RG_---0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1647_07 : ~halts (TM_from_str "1RB0RA_0LC1RG_0LD1LC_1RE1LF_1RA0LG_0LF0LC_0RE---") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1647_08 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD---_1LE0LG_1RF1LC_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 1000%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1647_09 : ~halts (TM_from_str "1RB0RA_0RC0RE_0RD---_0RE0LG_1LE0LF_1RD1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1647_10 : ~halts (TM_from_str "1RB0RA_1LC0LD_0LE1LD_0LB0RF_1RA1LE_1RG---_0LA0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1647_11 : ~halts (TM_from_str "1RB0RA_1LC0LD_0RD0LC_1RE1RF_1LF1RC_1RA0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RD_0LD0RC_1LE1LF_1RF1LC_1LA0RG_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1647_12 : ~halts (TM_from_str "1RB0RA_1LC0LF_---1LD_0LE1LB_1LF1LG_1RA1LF_0RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1647_13 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE1RB_0RB1LE_1RC---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1647_14 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF1LD_1RD1LE_---0LF_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1647_15 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC0LG_1LB1RF_1RC1RC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC0RG_1RB1LF_1LC1LC_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1647_16 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LE1LD_1LA0LG_1LE0LF_1RA1LF_---1RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1647_17 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE0LD_1RA1LD_0LF0LC_1LF1RG_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1647_18 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF1LD_0LE0LE_1LC0LD_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1647_19 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LG1LD_0LE0LB_0LF0LD_0RB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1647_20 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LG1LD_0LE0LB_0LF0LD_1RC---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1647_21 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD1LB_1RE0LD_0LF---_1LG1LF_1RB1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_1647_22 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD1LC_1RE---_1LG1LF_1LE0LF_0RB1LF") c0.
Proof. solve_bec7_vm 1000%N 4%nat E A B [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1647_23 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF1LD_0LE0LE_1LC0LG_1RA1LF_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_1647_24 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LB_1RA1LC_0RF0RB_1RG0LC_0LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.
