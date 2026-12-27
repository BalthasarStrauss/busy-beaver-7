(* BEC7_1685.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1685) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1685_00 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RF_1LE1LG_1RF1LC_1RA1LF_0RB---") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1685_01 : ~halts (TM_from_str "1RB0RA_0RC0RF_0LD0LB_1LE0LD_1RF1LC_---1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1685_02 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD0LB_1LE0LD_1RF1LC_1RA1LF_---1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1685_03 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0LD_1LE0LG_1LF1LC_1RA1LF_---1LB") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1685_04 : ~halts (TM_from_str "1RB0RA_1LC0LD_1LE1LD_0LB0RF_1RA1LE_1RG---_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1685_05 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RE_1RA1LF_---1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1685_06 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LF1LD_0RD1LE_0LB0RG_1LG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1685_07 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RE1LD_0LB---_1RA1LE_1LG0RE_0RG0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1685_08 : ~halts (TM_from_str "1RB0RA_1LC0LG_0RE0LD_1LB---_1RA1LF_1LE1RB_0LD0RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1685_09 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_1RD1LE_---0LB_1RA1LF_0LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1685_10 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1RD_0LE1LE_0RB1LD_0RB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=0001 *)
Lemma bec7_1685_11 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LE0LD_0LE0RB_1LF0LB_1RD1LG_1LC---") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1685_12 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE1LD_1LA---_0LF0RE_1LF0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1685_13 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA1LB_0RF1RB_0RG0RC_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=01 d1=01 *)
Lemma bec7_1685_14 : ~halts (TM_from_str "1RB0RA_1LC1LG_0RE0LD_0LC---_1LF0RF_1LB1RF_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RG_0LE0RD_0RC---_1RF0LF_1RB1LF_0LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1685_15 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD1LC_1LE0LD_1RF1LG_1RA1LF_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1685_16 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_1LE1LB_0RF1LG_1RD1RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_1RE1RB_0LF1RG_1LD1LF_---0RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1685_17 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RF1LD_0LE1LG_1LC0LE_1RA1LF_0RE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1685_18 : ~halts (TM_from_str "1RB0RA_1LC1RB_1RF1LD_0LE0LG_1LC0LA_1RA1LF_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1685_19 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LD1LB_1LE---_1RF0RD_1RA0LF_0LE1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_1685_20 : ~halts (TM_from_str "1RB0RA_1RC---_1RD1LF_1RE0RA_0LE0LC_1LC0LG_0RD0LD") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_1685_21 : ~halts (TM_from_str "1RB0RA_1RC0LG_0LD1LC_1RE0LE_1RA1LF_0LC0LB_---1LA") c0.
Proof. solve_bec7_vm 1000%N 3%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1685_22 : ~halts (TM_from_str "1RB0RA_1RC0RG_0LD---_0LE1LD_1LF0LE_1RG1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1685_23 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD0RB_---1LE_1LG0LF_1RA1LF_1LD0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1685_24 : ~halts (TM_from_str "1RB0RB_0LC1RD_1RA1LB_0RA0LE_---0LF_1RG1LF_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G [1] [0] [1] [1] 5000%N. Qed.
