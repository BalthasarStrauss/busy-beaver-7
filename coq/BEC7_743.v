(* BEC7_743.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 743) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_743_00 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RC_1RD1LE_1LF0RF_0LA1LF_0LB1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=0010 *)
Lemma bec7_743_01 : ~halts (TM_from_str "1RB0LG_1RC0RG_0RD1RG_0LE---_1LF0LF_1LA0LE_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LG_0LD1LG_0RE---_1RF0RF_1RA0RE_1LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A F F (@nil Sym) (@nil Sym) [0;0;1;0] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_743_02 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_0RE1LE_0LA0LF_1LA1RE_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_743_03 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RC_1RB0RE_1LF0RA_1LA1LE_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_743_04 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_0LE1LF_1LC0LF_0LA---_1RD1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_743_05 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RC_1LE1LF_1RE1RD_0LA0LD_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_743_06 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD0RF_1LE0LG_1LF0LD_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_743_07 : ~halts (TM_from_str "1RB0RA_0LB1LC_0LD1RA_1LE0LG_1RF0LG_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_743_08 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_0LF0RD_0RD0LG_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_743_09 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LD1LB_1RA1LD_0LG0RF_1RA---_0RB1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_743_10 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LD1LB_1LE---_1RA1LE_0LC1RG_0LG0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=10 d1=1 *)
Lemma bec7_743_11 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LE1LD_0LC0RG_1RA1LE_0LD0RE_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E A B [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_743_12 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LD1LB_1LE---_1RF---_1RA1LF_0LC0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_743_13 : ~halts (TM_from_str "1RB0RA_0LC0RA_1RF1LD_0LE1RF_1LC0LG_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_743_14 : ~halts (TM_from_str "1RB0RA_0LC0RF_1RF1LD_0LE0LB_1LF0LD_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_743_15 : ~halts (TM_from_str "1RB0RA_0LC1LE_1LD1LB_1LA0LF_1RA1LE_0LG---_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_743_16 : ~halts (TM_from_str "1RB0RA_0LC1LE_1RG1LD_1LE1LB_0LF1RG_0LG---_1RA1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_743_17 : ~halts (TM_from_str "1RB0RA_0LC1LF_1LD1LB_0LE0LD_1RA0LG_1RA1LF_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_743_18 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1LE1LC_0RB0LF_0LG0LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_743_19 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_0RE0LF_1LC0LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C A B [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_743_20 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LD1LC_0LE0LA_0LF1LE_1RG1RD_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_743_21 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LD_1RG0LF_0LD1RF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_743_22 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_1LE0LD_1RG0LF_1RC1RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_743_23 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RG_1LE0LC_1RF1LC_1RA1LF_0RF---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=11 *)
Lemma bec7_743_24 : ~halts (TM_from_str "1RB0RA_0RC0LF_1RD1RD_1RE0RG_1LF0RA_0LB1LB_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0RF_1LD1LD_1LE0LG_1RF0LA_0RB1RB_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B [1;0] [0;0] [1;1] [1;0] 5000%N. Qed.
