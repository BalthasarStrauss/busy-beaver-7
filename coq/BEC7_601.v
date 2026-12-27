(* BEC7_601.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 601) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_601_00 : ~halts (TM_from_str "1RB0RA_0RC0RG_0LD---_1LE0LD_1RG1LF_0LD0RE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=10 d1=11 *)
Lemma bec7_601_01 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1RA_1LE0LF_0LF0LE_0RA0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1LB_1RD1LA_1RE0RF_0RF0RE_0LA0RG_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E F [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_601_02 : ~halts (TM_from_str "1RB0RA_0RC1RE_0LD0LG_1LE0LC_1LF1LC_1RA1LF_---0RF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_601_03 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LE1LD_1RC0LB_1RA1LE_1LG0RE_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_601_04 : ~halts (TM_from_str "1RB0RA_1LC0LG_0LF1LD_0LE---_0RB1LF_1RE1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_601_05 : ~halts (TM_from_str "1RB0RA_1LC0LG_1RE0LD_1LB---_0LF1RE_1RA1LF_0LB0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_601_06 : ~halts (TM_from_str "1RB0RA_1LC0RA_1RE0LD_0LC1LB_1LD1RF_1LC1RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1LE0RD_0RC1RB_1RD1LF_1RC1LG_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_601_07 : ~halts (TM_from_str "1RB0RA_1LC0RC_0LE0LD_1LC1LF_1RA1LG_---1LE_1LE0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_601_08 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RE0LD_1LC1LG_---1RA_0LG0RE_1LD0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_601_09 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LE0LD_1LE0LF_1RA1LC_0LE0LG_0RD---") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_601_10 : ~halts (TM_from_str "1RB0RA_1LC1RG_0LF1LD_0LE0LG_0LC---_1RA1LB_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_601_11 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RD1LB_1RC1LE_1LD0LF_1LE0LF_---0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat E A A [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_601_12 : ~halts (TM_from_str "1RB0RA_1RC0LB_1LD1LG_1LB1LE_0RF0LB_0RC1RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RB_1RD1RG_1RB1RE_0LF0RB_0LC1LF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_601_13 : ~halts (TM_from_str "1RB0RA_1RC1RB_1RD1LC_0LE0LG_---0LF_1LC1LE_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_601_14 : ~halts (TM_from_str "1RB0RA_1RC1RF_1RD1RG_1LE1LD_1LF0LE_1RA0RD_---0RC") c0.
Proof. solve_bec7_vm 500%N 2%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_601_15 : ~halts (TM_from_str "1RB0RB_0RC1RG_1RD1RB_1LE1RD_0LF0LE_0RA1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LG_1LD1LB_1RE1LD_0RF0RE_0LA1RE_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_601_16 : ~halts (TM_from_str "1RB0RB_1LC0RA_1LD1LC_1RD1LE_1LG0LF_0LE---_1RA1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_601_17 : ~halts (TM_from_str "1RB0RB_1RC0RE_0RD1RC_1LE---_1LF1RA_0RG0LF_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LE_0LD1LC_1RE---_1RF1LA_0LG0RF_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_601_18 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LD1RC_1LA0LD_0RF1LE_1LG1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC1LE_1RD1LC_1RA0RD_0LF1RE_1RG1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_601_19 : ~halts (TM_from_str "1RB0RC_1LA1LE_1LD1RC_1LA0LD_0RG1RF_0LA1RE_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RE_1RD1LC_1RA0RD_0LG1LF_0RA1LE_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_601_20 : ~halts (TM_from_str "1RB0RC_1LC0RB_1LE1RD_---1RC_0RA0LF_0LE1LG_1LF0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat F B B (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_601_21 : ~halts (TM_from_str "1RB0RC_1LC1LG_0LD0LC_1RE1LC_0RF---_1RA0RE_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat C F A [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_601_22 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RE0LD_1LB0LC_1RB1RF_1LA1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LE0RD_1RB0RC_1LB1LF_1RA1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_601_23 : ~halts (TM_from_str "1RB0RC_1RC1LF_0LD0RA_0LF1LE_1LC0RD_1LB1RG_---0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat F A C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_601_24 : ~halts (TM_from_str "1RB0RD_0RC---_1RD0RA_1RE1RD_1LF0RD_1RA0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1LD0LA_1LE1LD_1RF0LD_1LA0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
