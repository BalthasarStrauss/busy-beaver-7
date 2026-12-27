(* BEC7_687.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 687) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_687_00 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_0LD0RA_0RG1RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_0RD0LA_0LG1LA_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_687_01 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_1LB0RA_0RG1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_1RB0LA_0LG1LA_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_687_02 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RD1RE_0RA0LF_1RA1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LD1LE_0LA0RF_1LA1LG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_687_03 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RD1RE_0RA0LG_1RA---_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LD1LE_0LA0RG_1LA---_0RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=01 *)
Lemma bec7_687_04 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD0LD_1LE0LC_1RA1LD_1LC0RA_---0RF") c0.
Proof. solve_bec7_vm 1000%N 4%nat D F B [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_687_05 : ~halts (TM_from_str "1RB0RF_1RC---_0LD1LC_1RE0LC_0RE1RA_1LF1LG_1RE1LD") c0.
Proof. solve_bec7_vm 500%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_687_06 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RG_0RA0LE_0LD1LC_0RG1RD_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LG_0LA0RE_0RD1RC_0LG1LD_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=001 *)
Lemma bec7_687_07 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RA_1LE0LD_1RB1LF_0LG0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LA_1RE0RD_1LB1RF_0RG0RD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_687_08 : ~halts (TM_from_str "1RB0RF_1RC1LB_0LD0RC_1RB1LE_---0LF_1LA0LG_1LC1LD") c0.
Proof. solve_bec7_vm 1000%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_687_09 : ~halts (TM_from_str "1RB0RF_1RC1LG_1RD---_1RE1RA_0LF1RF_0RA1LA_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RG_1LD---_1LE1LA_0RF1LF_0LA1RA_0RF0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B G G (@nil Sym) (@nil Sym) [0;0;1;0] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_687_10 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LD0RB_1LA0LE_---1RA_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LD_1RD0LB_1RA0RE_---1LA_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_687_11 : ~halts (TM_from_str "1RB0RF_1RC1RF_1RD1RF_1LE1RD_1LB0LE_0RA0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LF_1LD1LF_1RE1LD_1RB0RE_0LA0RG_---0RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_687_12 : ~halts (TM_from_str "1RB0RG_0LC1RD_1LA0LC_0RE---_1LF1RE_1RE1LA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LD_1RA0RC_0LE---_1RF1LE_1LE1RA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_687_13 : ~halts (TM_from_str "1RB0RG_0LC1RD_1RB1LC_1RA0LE_1LD1LF_---1LD_0RA1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E G A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_687_14 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD0RD_1LE1RA_0LE0LF_1RB1LD_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LB_1RD0LD_1RE1LA_0RE0RF_1LB1RD_---0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E F [1] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_687_15 : ~halts (TM_from_str "1RB0RG_0RC1LF_1RD---_1LE1RD_0LF0LE_1RA1LF_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RF_1LD---_1RE1LD_0RF0RE_1LA1RF_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_687_16 : ~halts (TM_from_str "1RB0RG_0RC1RG_0LD---_0RE0LD_1LF1RA_1LD1RF_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LG_0RD---_0LE0RD_1RF1LA_1RD1LF_1LE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_687_17 : ~halts (TM_from_str "1RB0RG_0RC1RG_0RD---_1LE0RD_0LE0LF_1RA1LA_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LG_0LD---_1RE0LD_0RE0RF_1LA1RA_1LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_687_18 : ~halts (TM_from_str "1RB0RG_1LC0LD_1LE1LD_0LB0RF_1LF---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G A [1] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=1 *)
Lemma bec7_687_19 : ~halts (TM_from_str "1RB0RG_1LC0LE_1LA1LD_1LB---_1RF0LE_0RF0RA_0LE0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_687_20 : ~halts (TM_from_str "1RB0RG_1LC1LE_0RC1RD_0RA0LE_1LF1RE_1LC0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RE_0LC1LD_0LA0RE_1RF1LE_1RC0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_687_21 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LD1RC_0RE0LD_0LC1RF_0RA1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1RF_1RD1LC_0LE0RD_0RC1LF_0LA1LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_687_22 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1RE0LC_1LF0LG_0RB1LE_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_---0RD_1LE0RC_1RF0RG_0LB1RE_0LG1LB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=01 *)
Lemma bec7_687_23 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_1LB0LE_1RF0RE_1RA---_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_1RB0RE_1LF0LE_1LA---_1RD1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_687_24 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_1RE1LD_1RC0RF_0RA1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_1LE1RD_1LC0LF_0LA1LF_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.
