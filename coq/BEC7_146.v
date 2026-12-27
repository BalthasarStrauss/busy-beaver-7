(* BEC7_146.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 146) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_146_00 : ~halts (TM_from_str "1RB0RA_1LC0LD_0LE1LD_0LB0RG_1RF1LE_0RA0RF_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_146_01 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LE_1RF0RG_1RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_146_02 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_1LF---_0RG1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_146_03 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_1LF---_1RA1LF_1RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_146_04 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RG_1LF---_1RC1LG_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_146_05 : ~halts (TM_from_str "1RB0RA_1LC0LF_---0LD_1LE1LG_0RB1LE_1RA1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_146_06 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LB---_1RA1LE_0LB1RG_1LF0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_146_07 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LB---_1RA1LE_0LG1RF_1LC0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_146_08 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LD1LC_1RD1LE_---1RF_0RB1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_146_09 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE0LG_0RB1LE_1RC---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_146_10 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC0LC_1LB0RF_1RG1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC0RC_1RB0LF_1LG1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_146_11 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE0RD_1LC0LG_1RA1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0001 *)
Lemma bec7_146_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LG0LD_0LE0LB_0RF0LG_1LB---_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_146_13 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF0LD_0LE---_1RF1RE_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_146_14 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF1LD_0LE0LG_1RA1LE_0LE---_1LG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_146_15 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF1LD_1LE1LF_1RB---_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_146_16 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LF1LD_1RC0LE_1LC0LG_1RA1LF_---0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_146_17 : ~halts (TM_from_str "1RB0RA_1LC0RG_0RD1LB_1LF0LE_1LD---_1RA1LF_1RB1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_146_18 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RG1LD_1RE---_1LC1LF_1LE0LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_146_19 : ~halts (TM_from_str "1RB0RA_1LC1LD_1LF0LD_1LE1RA_1LC0LG_1RA1LF_0LE---") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_146_20 : ~halts (TM_from_str "1RB0RA_1LC1LG_0RE0LD_0LC0RF_1LB0RD_1RE---_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_0LE0RD_0RC0LF_1RB0LD_1LE---_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_146_21 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RD0LC_1RE0RE_1LG1RF_0RD---_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0LD0RC_1LE0LE_1RG1LF_0LD---_1LB0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_146_22 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_1RE1LG_1RF0RE_---0RA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_1LE1RG_1LF0LE_---0LA_1LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_146_23 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RG1LD_1RE---_1LC1LF_1LE0LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_146_24 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LD1LB_1LE1LD_1RF1RG_---1RA_0LD0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
