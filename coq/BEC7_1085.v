(* BEC7_1085.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1085) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1085_00 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE1RD_1LF0RD_0LA0LE_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1085_01 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD0RB_0RE---_1LF0RE_0LF0LA_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LA_1LD0LB_0LE---_1RF0LE_0RF0RA_1RA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1085_02 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1RC_1LA0LD_0RF0LC_1RA0RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD1LC_1RA0RD_0LF0RC_1LA0LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1085_03 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RF_0LE---_1RA1LD_1RF1LG_1LF1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1085_04 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LE1RD_0LD1LB_1RF---_1RA1LF_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1085_05 : ~halts (TM_from_str "1RB0RA_0LC1LB_1RG1LD_1LE1RB_0LF---_1RE0LG_1RA1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1085_06 : ~halts (TM_from_str "1RB0RA_0LC1LD_1RG1LD_1LE1LB_0LF0LB_0LG---_1RA0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1085_07 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RG1LD_1LE1LB_0LF1RC_0LG---_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1085_08 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LE1LD_0LE---_0RB0LC_1LG1RA_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1085_09 : ~halts (TM_from_str "1RB0RA_0LC1RA_---1LD_0LE0LG_1LF0LA_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1085_10 : ~halts (TM_from_str "1RB0RA_0LC1RD_1RA1LD_1LE1RF_0LB---_0LG1LF_1RC1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1085_11 : ~halts (TM_from_str "1RB0RA_0RC0LD_0LD0LE_1LB0RF_1LF---_1LG0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1085_12 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD---_1LE0LD_1LG1LF_0LD0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1085_13 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD---_1LE0LD_1LG1LF_1LC0RG_1RB1LD") c0.
Proof. solve_bec7_vm 500%N 4%nat E A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1085_14 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0RD_1LE---_1RB0LF_1LG0LE_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LA_0RD0LD_1RE---_1LB0RF_1RG0RE_0LC1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E G [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1085_15 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RG_0RE1LF_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1085_16 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LB---_1RA1LE_0LB0RG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1085_17 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_1RC0LE_0RB1LG_1RA1LF_---0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=1 d1=1 *)
Lemma bec7_1085_18 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LG1LD_1RD0LE_0RB1LE_1RA1LF_0RB---") c0.
Proof. solve_bec7_vm 1000%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1085_19 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE0LD_1LB---_1RA1LE_0LB1RG_1LG1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1085_20 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LF1LD_0LE---_0RB0LF_1RA0RD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1085_21 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RD1LD_0LB1LE_---1LF_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1085_22 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC0RA_1LB1RF_0RG1RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC0LA_1RB1LF_0LG1LC_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1085_23 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LE0LD_0LE0RB_1LF0LG_1RD1LG_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1085_24 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LE0LD_0RA1LG_1LE0LF_1RA1LF_1RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
