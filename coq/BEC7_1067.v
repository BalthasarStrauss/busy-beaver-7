(* BEC7_1067.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1067) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1067_00 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_0LE---_0RB1LE_0RB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1067_01 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RF1LD_0LE0LB_1LC0LE_1RA1LF_---1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1067_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RD0LC_0RE---_1RG0LF_1LE1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1067_03 : ~halts (TM_from_str "1RB0RA_1LC0RB_0LF1LD_0LE---_1RA1LE_1LG1RB_1LF0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1067_04 : ~halts (TM_from_str "1RB0RA_1LC0RB_1RC1LD_0LE1LF_1RA1LE_0LG---_1LG0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1067_05 : ~halts (TM_from_str "1RB0RA_1LC0RD_0RF1LD_1LE0LF_0LB---_1RA1LG_1LF0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1067_06 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE1LD_0LB0LB_1RF---_0LD1LG_1RA1LG") c0.
Proof. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1067_07 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_0LC1LE_1LC0RG_---1LB_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LF_1LA0RD_0RC1RE_1RC0LG_---1RB_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=10 d1=1 *)
Lemma bec7_1067_08 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RD1LB_0LB0LE_1RA1LE_0RG1LD_---0LE") c0.
Proof. solve_bec7_vm 1000%N 2%nat E A B [1;0] [1;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1067_09 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF0LD_1RE0LC_1LD---_1LG1LD_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1067_10 : ~halts (TM_from_str "1RB0RA_1LC1LF_0RE0LD_0LC1RF_1LB0RD_1RE1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RF_0LE0RD_0RC1LF_1RB0LD_1LE1LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1067_11 : ~halts (TM_from_str "1RB0RA_1LC1LF_1RE0LD_1LB0LG_1RA1LE_1RC0RE_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1067_12 : ~halts (TM_from_str "1RB0RA_1LC1LG_1RD1LD_1LC0LE_1RA0LF_0LE---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1067_13 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD0LC_1RE0LF_1LB0RF_1LD1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LA_0RD0RC_1LE0RF_1RB0LF_1RD1LG_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1067_14 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD1LC_1LE0LD_1LF1LG_1RA1LF_---0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_1067_15 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB1LD_1LE0LG_1RF---_1LC1LG_1LF0LG") c0.
Proof. solve_bec7_vm 1000%N 4%nat F A B [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1067_16 : ~halts (TM_from_str "1RB0RA_1LC1RB_1LD0LD_1LE0LF_1RF---_1LG1RC_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1067_17 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LE1LD_0LB0LB_1RF1LG_0LD0RA_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1067_18 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RD1LD_1LC0LE_1RA0LF_0LE---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1067_19 : ~halts (TM_from_str "1RB0RA_1RC---_0LD1LG_1RA1LE_0LC0LF_0LE0LG_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_1067_20 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0RD_0RF1LE_1LD0LE_0LE0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LA_0RD0LD_0LF1RE_1RD0RE_0RE0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1067_21 : ~halts (TM_from_str "1RB0RA_1RC1RA_1RD0LD_1LE1LC_1LG0LF_---1RB_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=0011 *)
Lemma bec7_1067_22 : ~halts (TM_from_str "1RB0RA_1RC1RB_1RD---_1RE1LB_1LF1RA_0RB1LG_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LB_1LD---_1LE1RB_1RF1LA_0LB1RG_1RF0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B G G (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_1067_23 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LB0RA_---1RE_0LF0LG_1LC0LE_1LF1RG") c0.
Proof. solve_becpos7_vm 1000%N 0%nat F A (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1067_24 : ~halts (TM_from_str "1RB0RB_0LC0RC_1RE1LD_1RB0LD_1RA1RF_0RG---_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0RC0LC_1LE1RD_1LB0RD_1LA1LF_0LG---_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.
