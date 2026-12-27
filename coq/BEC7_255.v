(* BEC7_255.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 255) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_255_00 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_1LC1LE_0RB0LF_1LG0LF_1LD---") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_255_01 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LE1LD_1LC1LF_0RB0LE_0LG0LA_0RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_255_02 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RF_1LE1LG_1LF1LC_1RA1LF_0RB---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_255_03 : ~halts (TM_from_str "1RB0RA_0RC0LD_1LD---_0LE0RG_1LF0LB_1RG0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_255_04 : ~halts (TM_from_str "1RB0RA_0RC0RA_0LD0RC_1LE---_1LF0LC_1LG0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_255_05 : ~halts (TM_from_str "1RB0RA_0RC0RA_0LD0RC_1LE---_1LF0LC_1RG0LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_255_06 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD0LD_1LE0LD_1LF1LC_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=0011 *)
Lemma bec7_255_07 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD---_1LE1LG_1LA1LF_0LG1LG_1LD0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_255_08 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1RA_1LE1LG_0LF0LE_0RA0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1LA_1RE1RG_0RF0RE_0LA0RC_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E F [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_255_09 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LG_1RA---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_255_10 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB1RF_1RA1LE_0LF0RG_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_255_11 : ~halts (TM_from_str "1RB0RA_1LC0LE_1RF1LD_0RD1LE_0LB0RG_1RA1LF_0RF---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_255_12 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LB---_1RA1LE_0LG1RF_1LC0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_255_13 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LB0RE_1RA1LE_0LG0RE_1LB---") c0.
Proof. solve_bec7_vm 1000%N 3%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_255_14 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_0LC1LG_1RF---_1RA1LF_0RB1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_255_15 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LF1LD_0LE---_1LC0LD_1RG0RG_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_255_16 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE---_0RB1LE_0RE---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_255_17 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0RD1LE_0LB---_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_255_18 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RE0LD_0LC0RG_1LF0RD_1LC1LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LE0RD_0RC0LG_1RF0LD_1RC1RA_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_255_19 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF1LD_1RC0LE_1RF---_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_255_20 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LB1RD_1LE0RD_0LC0LF_0LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_255_21 : ~halts (TM_from_str "1RB0RA_1LC1LF_1LE0LD_1LB---_1RA1LE_1RG1RA_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_255_22 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LD1LB_1LE---_1RF0RD_1RA0LF_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_255_23 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB1RD_1LF0LE_---1LF_1LG0LD_1LC1LF") c0.
Proof. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_255_24 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RD0LD_1LE0LF_1LC---_1LG0LG_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [0;1] [1;1] 5000%N. Qed.
