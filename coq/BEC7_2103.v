(* BEC7_2103.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2103) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=10 d1=1 *)
Lemma bec7_2103_00 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD1RD_0LE0LB_1LF1LD_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A B [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2103_01 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LD0LA_1LE---_1LG0LF_0LC1LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2103_02 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD---_1LE0LD_1RG1LF_0LD0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_2103_03 : ~halts (TM_from_str "1RB0RA_1LC0LD_0LE1LD_0LB0RG_1RE1LF_1RA1LF_0RF---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2103_04 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_1RF0LE_0RF0RA_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2103_05 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RF_1RA1LE_1RF0RG_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2103_06 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LF1LD_0RD1LE_0LB0RG_1RA1LF_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2103_07 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LB0RC_1RA1LE_0LB1LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2103_08 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RB1LD_0LE1LC_0LF1LC_0RB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2103_09 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE1RE_0RB1LE_0LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2103_10 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF0LD_0LE---_0RB1LE_1RD1RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2103_11 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LG1LD_0LE0LB_1LF0LD_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_2103_12 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LG1LD_1RE---_1LB1LF_1LE0LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2103_13 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RE0LD_1LB0LG_1RA1LE_1RD0RE_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2103_14 : ~halts (TM_from_str "1RB0RA_1LC1LG_0RE0LD_0LC0RF_1LB0RD_1RE---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_0LE0RD_0RC0LF_1RB0LD_1LE---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_2103_15 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_0RE1LC_1LB1RF_1RE0RG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_0LE1RC_1RB1LF_1LE0LG_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2103_16 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LE0LG_1RF1LC_---0RA_0LE1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2103_17 : ~halts (TM_from_str "1RB0RA_1LC1RF_---0LD_1LE1LF_1RA1LG_0LC0RA_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2103_18 : ~halts (TM_from_str "1RB0RA_1LC1RF_---1LD_0LE0LF_0LF---_1RA0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_2103_19 : ~halts (TM_from_str "1RB0RA_1LC1RF_0LG0LD_1LE1LC_1RA1LD_0LE1RA_---1RB") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_2103_20 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LE1LD_0LC0LF_0LF---_1RA0RD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_2103_21 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LF1LD_0LE0LF_0LC---_1RA1LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2103_22 : ~halts (TM_from_str "1RB0RA_1RC0LD_0LB0RF_1LE1LD_1RF0LG_---1RA_0LB1RG") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2103_23 : ~halts (TM_from_str "1RB0RA_1RC0LE_1RD1LF_1LE---_0LA0LF_1LD1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2103_24 : ~halts (TM_from_str "1RB0RA_1RC0LE_1RD1LG_1LE---_0LA0LF_1LD1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
