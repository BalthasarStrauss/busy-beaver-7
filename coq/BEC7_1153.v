(* BEC7_1153.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1153) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1153_00 : ~halts (TM_from_str "1RB0RA_0RC---_0LD1LG_0RE1LF_0LF0LB_1RC0LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1153_01 : ~halts (TM_from_str "1RB0RA_0RC0RC_0LD0LG_1LE1LF_---0LF_1RC1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1153_02 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD0LB_1LE0LD_1LF1LC_1RA1LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=001 *)
Lemma bec7_1153_03 : ~halts (TM_from_str "1RB0RA_0RC1LG_1LD1RA_0LE---_0RG0LF_1LE0LD_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RG_1RD1LA_0RE---_0LG0RF_1RE0RD_1RF1RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat A F F (@nil Sym) (@nil Sym) [0;0;1] [1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1153_04 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0LB_1LE0LG_1LF1LC_1RA1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1153_05 : ~halts (TM_from_str "1RB0RA_1LB0LC_1RD0LF_0RE1LA_1LB0RD_0LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1153_06 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LE_1RG---_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1153_07 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RG_0LF1RE_1RA1LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1153_08 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE0LD_1LB---_1RA1LG_0LD0RG_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1153_09 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RF1LD_0LE---_0RB1LE_1LE1LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1153_10 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF1LD_0RD1LE_0LB---_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1153_11 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1LE0LG_1RF0LC_1RA1LF_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1153_12 : ~halts (TM_from_str "1RB0RA_1LC1LD_1RF1LD_0LE0RG_1LC0LD_1RA1LF_---1RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1153_13 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LE0LD_1LE1LG_1LF1LC_1RA1LF_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1153_14 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF1LD_0LE0RC_1LC0LE_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1153_15 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LF1LD_1LE---_1LB0RB_1LG0LF_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1153_16 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RG0LD_1RE---_1LF0LA_1LB0LF_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1153_17 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD1RC_0LF0LE_0LF1LB_1RG0RB_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_1153_18 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE0LD_1LE1LF_1RA1LC_0LC0LG_---0RD") c0.
Proof. solve_bec7_vm 1000%N 3%nat C A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1153_19 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RF1LD_0LE0LB_1LC0LE_1RA1LF_---0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1153_20 : ~halts (TM_from_str "1RB0RA_1RC0LE_1LD1LF_1LE1RD_0LA0LC_---1RG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1153_21 : ~halts (TM_from_str "1RB0RA_1RC1LF_0RD0RA_0LE0RD_0LB---_1LG0LC_1LB1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_1153_22 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD0RA_1LE1LD_1RF---_1LG0LF_1LB1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat G A A [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1153_23 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD1RG_0RF1LE_1LD0LE_1LA0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD1LG_0LF1RE_1RD0RE_1RA0LC_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1153_24 : ~halts (TM_from_str "1RB0RA_1RC1RC_0LD0RG_1LD0LE_1LF1LE_1RG0LD_---1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
