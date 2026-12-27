(* BEC7_792.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 792) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_792_00 : ~halts (TM_from_str "1RB1RB_0RC---_1LD1RC_0RE1LG_1LF1RE_1LG0LF_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC---_1RD1LC_0LE1RG_1RF1LE_1RG0RF_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_792_01 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RF_0RE1RD_1LF1RC_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LF_0LE1LD_1RF1LC_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat D G G [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_792_02 : ~halts (TM_from_str "1RB1RC_1LC0RB_0LD1LC_1RA0LE_1LG0LF_0RC0RA_1RA---") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_792_03 : ~halts (TM_from_str "1RB1RC_1RC0LG_1RD1LC_0LE0RD_0RC1LF_1RA1LB_0LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_792_04 : ~halts (TM_from_str "1RB1RC_1RC1LB_1LD0RC_1RA0LE_---1LF_1LG0LF_1RB0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_792_05 : ~halts (TM_from_str "1RB1RD_0LC---_1RD1LC_1RA0LE_0LF1LF_1RG0LE_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_792_06 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LB_1RE1LB_---0RF_1RG0RF_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RB_1LE1RB_---0LF_1LG0LF_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_792_07 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RE0RD_0RG0LE_1RF0LA_1LB1RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_1LE0LD_0LG0RE_1LF0RA_1RB1LF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_792_08 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LD1RC_0RE0LD_1LF1RA_0LC---_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LG_1RD1LC_0LE0RD_1RF1LA_0RC---_0LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_792_09 : ~halts (TM_from_str "1RB1RD_1LC1RF_0RD0LC_1LE0LF_1LC0RE_1RG1RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LF_0LD0RC_1RE0RF_1RC0LE_1LG1LD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_792_10 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0RA_1LE1RA_1RB0RF_1LG1RF_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_1LD0LA_1RE1LA_1LB0LF_1RG1LF_0RE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_792_11 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0RC_0LE1RA_0LG1LF_1LE1RG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_792_12 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_0LG0LF_1RA1LD_1RC---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_792_13 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA0RC_0RE0LF_0LF0RD_1LG---_1LB1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_792_14 : ~halts (TM_from_str "1RB1RD_1RC1LG_1RD0RC_0LE1LF_---1LA_0LA1LF_0LD1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_792_15 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LD1RF_0RF1LE_1RC0LE_1LG---_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LA_0RD1LF_0LF1RE_1LC0RE_1RG---_0LC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_792_16 : ~halts (TM_from_str "1RB1RD_1RC1RD_1LB0RG_1LF0RE_0RD---_0LF0LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LD_1RB0LG_1RF0LE_0LD---_0RF0RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_792_17 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LA0LA_1LE0RD_0LE1LA_0RG---_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_1RA0RA_1RE0LD_0RE1RA_0LG---_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_792_18 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RC_1RD1LA_1LF0RE_0LF1LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD1LC_1LD1RA_1RF0LE_0RF1RA_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_792_19 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1RC_1RE1LG_1LF0RE_0LF1LA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1LC_1LE1RG_1RF0LE_0RF1RA_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_792_20 : ~halts (TM_from_str "1RB1RE_0RC1RE_1LD1RA_1LA0LD_0RG1RF_1LD1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LE_1RD1LA_1RA0RD_0LG1LF_1RD1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_792_21 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0RD_1LB1RD_0RE1RF_0LC1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0LD_1RB1LD_0LE1LF_0RC1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_792_22 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD0LB_0LE1LG_1RF0LE_0RF0RA_---0RC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_792_23 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RE0LD_0LC1LB_1RB1RF_0LD0RG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LA_1LE0RD_0RC1RB_1LB1LF_0RD0LG_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_792_24 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LC1LD_1RA1RE_0RF1LB_1RG---_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LB_0RC1RD_1LA1LE_0LF1RB_1LG---_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
