(* BEC7_434.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 434) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_434_00 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LD1LB_1RE---_1RA1LE_0RG0RE_0LB---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_434_01 : ~halts (TM_from_str "1RB0RA_0LC0RA_0LD1LC_1LE0RB_1LF0LD_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_434_02 : ~halts (TM_from_str "1RB0RA_0LC0RA_0RE1LD_0LE---_1LF0LE_1RG1LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_434_03 : ~halts (TM_from_str "1RB0RA_0LC0RA_1LE1LD_0LE1LF_1RA1RC_1LE0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_434_04 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LE0LD_1LB1LG_1RA1LC_---0RG_1LB0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat C A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_434_05 : ~halts (TM_from_str "1RB0RA_0LC1RE_1RB1LD_1LC0LF_0RG0RA_0RB0LD_0RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E A [1] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_434_06 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LE1LD_0LE0RC_1LF0LC_1RA1LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_434_07 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RA1LD_0LE1LC_1RC0LD_0RG1LC_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_434_08 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LD_1RG1LF_1RD1RD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_434_09 : ~halts (TM_from_str "1RB0RA_0RC0LB_1LD1RB_0LD1LE_1RF0LG_1RA1LF_0RB---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_434_10 : ~halts (TM_from_str "1RB0RA_0RC0LF_0LD---_1LE0LC_1LF1LC_1LG0RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=011 *)
Lemma bec7_434_11 : ~halts (TM_from_str "1RB0RA_0RC0RA_1LD0LF_0LE1LG_1RA0LB_1LC0LD_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_434_12 : ~halts (TM_from_str "1RB0RA_0RC0RC_1RD---_1LE0LG_0LF0LD_1RA1LG_1LF0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_434_13 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0LB_1LE0LG_1RF1LC_1RA1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_434_14 : ~halts (TM_from_str "1RB0RA_0RC1RG_0LD1RF_1LE---_0LF0LE_0RB1RD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LG_0RD1LF_1RE---_0RF0RE_0LB1LD_1LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_434_15 : ~halts (TM_from_str "1RB0RA_1LC0LD_0RD0LC_1RE1RG_1LF1RC_1LC0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RD_0LD0RC_1LE1LG_1RF1LC_1RC0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_434_16 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1LF0LG_1RA1LB_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_434_17 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_1LF1RG_1RE---_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_434_18 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_1RF---_1RA1LF_1RA---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_434_19 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RE_0RE1RF_0LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_434_20 : ~halts (TM_from_str "1RB0RA_1LC0LF_0LD1LC_1RE1LD_1LB1RG_1RA1LF_---0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_434_21 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LD0LD_0LE0RB_1RA0RC_---1LG_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_434_22 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LB---_1RA1LG_0LD0RC_1LE1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_434_23 : ~halts (TM_from_str "1RB0RA_1LC0LG_---0LD_0LE1LF_0LF1LF_1RG0RB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_434_24 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LE0LD_0RB---_1RF1LE_1LE1RB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
