(* BEC7_292.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 292) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_292_00 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LD1LC_1RB1LE_1LB1RF_---1LG_0LE0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_292_01 : ~halts (TM_from_str "1RB0RA_0LC1RG_1LD1LC_1RE1LF_---1RA_0LF0LB_0LC0RE") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_292_02 : ~halts (TM_from_str "1RB0RA_0RC0LC_0LD0RG_1LE0LF_1RG1LF_0LD---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_292_03 : ~halts (TM_from_str "1RB0RA_0RC0LG_0LD1LC_1LE0LC_1LF1LB_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_292_04 : ~halts (TM_from_str "1RB0RA_0RC0RA_0LD1LE_1LE---_1LF0LC_1LG0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_292_05 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD---_1LE0LD_1RG1LF_1RE0LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_292_06 : ~halts (TM_from_str "1RB0RA_0RC1RA_0LD0LG_1LE0LD_1RF1LC_1RA1LF_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_292_07 : ~halts (TM_from_str "1RB0RA_1LC0LD_1RE1LD_0LB0RF_---1LF_1RC1LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=01 *)
Lemma bec7_292_08 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LD0LD_0RE0LC_1RF1RG_1LD0RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0RE_1RD0RD_0LE0RC_1LF1LG_1RD0LC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_292_09 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LD1LC_1RE1LD_1RD1RF_---0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_292_10 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE0LD_1LE0RB_1LF1RC_1RD---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_292_11 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LE1LD_1LA1LG_1LE0LF_1RA1LF_---0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_292_12 : ~halts (TM_from_str "1RB0RA_1LC0RD_0LD0LB_1LE1RA_1LF1LE_1RD0LG_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_292_13 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF1LD_1LE1LG_0LB---_1RA1LC_1LE0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_292_14 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF1LD_0LE0LB_1LC0LE_1RG---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_292_15 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LE1LD_0LC0LG_1RF---_1RA1LF_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_292_16 : ~halts (TM_from_str "1RB0RA_1LC1RD_0LF1LD_0LE1LC_1LC---_1RG0LG_1RA1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_292_17 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RF1LD_0LE---_1LB0LE_1RA1LF_---0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_292_18 : ~halts (TM_from_str "1RB0RA_1RC0RE_1LD0LD_1RA1LC_1LG1LF_0LE0LE_0RC---") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_292_19 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LC1LD_0RD1LE_0LF---_1LG0LD_1RA1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_292_20 : ~halts (TM_from_str "1RB0RA_1RC1LD_0LB0RA_1LB1LE_1LF1RG_1RD---_0LF0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_292_21 : ~halts (TM_from_str "1RB0RA_1RC1LD_0LB0RA_1LF0LE_0LF---_1LG0LF_1LB0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_292_22 : ~halts (TM_from_str "1RB0RA_1RC1RC_0LD0LG_1LF1LE_---0LC_0RC1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_292_23 : ~halts (TM_from_str "1RB0RB_0LC0LF_0LD1RC_0LE1LB_1RF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_292_24 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LD1RC_0LE0LD_1RF1LE_0RG1RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RD1LC_0RE0RD_1LF1RE_0LG1LA_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
