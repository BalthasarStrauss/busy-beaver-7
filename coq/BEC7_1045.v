(* BEC7_1045.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1045) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1045_00 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD---_1LE0LC_1LF1LC_1RA1LF_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1045_01 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD---_1RE0RD_1LF0RA_1RD1LG_0LG1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RG_0RD---_1LE0LD_1RF0LA_1LD1RG_0RG1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1045_02 : ~halts (TM_from_str "1RB0RA_0RC0RA_1LD1LE_1RE---_1LF0LC_1LG1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1045_03 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LB0LD_0LE---_1RF1LC_1LG0LC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1045_04 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1RA_1LE0RD_0LF0LE_0RA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1LA_1RE0LD_0RF0RE_0LA0RG_0RD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E F [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1045_05 : ~halts (TM_from_str "1RB0RA_1LC0LD_0LE1LD_0LB0RG_1RF---_1LF1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1045_06 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RE_1RF1RG_---0RA_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=0001 *)
Lemma bec7_1045_07 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1LF1LG_1RA1LB_0LC---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1045_08 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LE_1RF1RG_0LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1045_09 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RF_1RA1LE_0RG1RG_---0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1045_10 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB1LF_1RA1LE_0RG---_0RE0RG") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1045_11 : ~halts (TM_from_str "1RB0RA_1LC0LE_0LD0LB_1LE---_1LF0LF_1RG1LE_1RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1045_12 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RD1LD_0LB1LE_1LF---_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1045_13 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RD1LD_0LB1LE_1LF---_1RA1LF_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1045_14 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE1LE_0RB1LD_0RB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1045_15 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC1RF_1LB0RD_0LF1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC1LF_1RB0LD_0RF1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1045_16 : ~halts (TM_from_str "1RB0RA_1LC0RC_0LE1LD_0LB0LF_1RA---_1LG0LG_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1045_17 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RF1LD_0LE0LB_1LC0LE_1RA1LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1045_18 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RF1RD_0LE1LD_1LB0LE_1RA1LF_---1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1045_19 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RD0LC_1RE1RG_1LF1RC_---0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0LD0RC_1LE1LG_1RF1LC_---0RB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_1045_20 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_0RB1LG_1RF---_1LD1LG_1LF0LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat F A B [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1045_21 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LG0LD_1LE1RB_1RA1LF_1LE0LC_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1045_22 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LD1LB_0LE1LD_1RF1RG_1RA---_0LD0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_1045_23 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LD1LB_1LE0LE_1LF0LD_1RC1LE_---0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1045_24 : ~halts (TM_from_str "1RB0RA_1RC0LB_0LD1LC_1RE0LE_1RA1LF_1LA0LG_1RC---") c0.
Proof. solve_bec7_vm 1000%N 3%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
