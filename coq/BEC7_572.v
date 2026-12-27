(* BEC7_572.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 572) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_572_00 : ~halts (TM_from_str "1RB1RC_1LA0RF_1LE0RD_0RC---_0LE1LA_1LG1RF_0RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LF_1RE0LD_0LC---_0RE1RA_1RG1LF_0LE0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_572_01 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1RC_0LG1RF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1LC_0RG1LF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_572_02 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1RG_0LA1RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1LG_0RA1LF_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_572_03 : ~halts (TM_from_str "1RB1RC_1LB1RA_1LD---_0LF0LE_1LE1LD_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_572_04 : ~halts (TM_from_str "1RB1RC_1LC0RB_0LD1LC_1RA1LE_1LF1LF_1RA0LG_---0LE") c0.
Proof. solve_bec7_vm 1000%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_572_05 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RE0LD_1LB0LD_---0RA_1RB0LG_0RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LF_1LE0RD_1RB0RD_---0LA_1LB0RG_0LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_572_06 : ~halts (TM_from_str "1RB1RC_1RC---_1LD1RC_1LE0LD_0RF1RA_0RG1RE_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC---_1RD1LC_1RE0RD_0LF1LA_0LG1LE_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_572_07 : ~halts (TM_from_str "1RB1RC_1RC1RE_1LD0RC_0LD1LA_0RF---_1LD1RG_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LE_1RD0LC_0RD1RA_0LF---_1RD1LG_0LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_572_08 : ~halts (TM_from_str "1RB1RD_0RC0RD_1LA---_1LE0RA_1LF1RE_1RG0LF_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LD_1RA---_1RE0LA_1RF1LE_1LG0RF_0RB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_572_09 : ~halts (TM_from_str "1RB1RD_0RC1RE_1RD---_0RE0RA_1LF0RD_0LF1LG_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LE_1LD---_0LE0LA_1RF0LD_0RF1RG_0RB1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_572_10 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LB_1RG1LE_1LB1RF_1RE0RF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RB_1LG1RE_1RB1LF_1LE0LF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F B C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_572_11 : ~halts (TM_from_str "1RB1RD_1LC1RB_0RD0LC_1LB1RE_---0RF_1RA0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0LD0RC_1RB1LE_---0LF_1LA0LG_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_572_12 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LA1RF_1RE0LF_1LD1RD_0RB0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LG_0RA1LF_1LE0RF_1RD1LD_0LB0RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_572_13 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_1RB0LF_---1LG_1LE0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_572_14 : ~halts (TM_from_str "1RB1RD_1RC1LB_0RD0RC_1LE1RD_1RA0LF_0LG1LF_1LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_572_15 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LD0RG_1LE0RC_1LF0LE_0RB1LF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LA_0RD0LG_1RE0LC_1RF0RE_0LB1RF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_572_16 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LD0RG_1RF1LE_0LD0LE_1LG---_0RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LA_0RD0LG_1LF1RE_0RD0RE_1RG---_0LB0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_572_17 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LD0RB_1RF0LE_0LD1LC_0RG1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LB_1RD0LB_1LF0RE_0RD1RC_0LG1LA_0RB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B E C [1] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_572_18 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LD0RB_1RF0LE_0LD1LC_1RG1RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LB_1RD0LB_1LF0RE_0RD1RC_1LG1LA_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_572_19 : ~halts (TM_from_str "1RB1RE_0RC0LB_1LB1RD_0RE---_1LF0RA_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RB_1RB1LD_0LE---_1RF0LA_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_572_20 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD0LD_0RA1LG_1RF---_1LG1RF_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LB_1RD0RD_0LA1RG_1LF---_1RG1LF_0RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_572_21 : ~halts (TM_from_str "1RB1RE_0RC1RF_1LD1RA_1LA0LD_1LD1RE_0RG1LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LF_1RD1LA_1RA0RD_1RD1LE_0LG1RC_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_572_22 : ~halts (TM_from_str "1RB1RE_1LC---_0LE1LD_1LE0RG_0RF0LC_1RG0RA_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_0RE1RD_1RE0LG_0LF0RC_1LG0LA_1LD0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_572_23 : ~halts (TM_from_str "1RB1RE_1LC---_1RE1LD_0LC0LD_0RF1RA_0RG1RC_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1LE1RD_0RC0RD_0LF1LA_0LG1LC_1RC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_572_24 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RD0LC_1LE0RB_1LF0RB_1LB1LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_0LD0RC_1RE0LB_1RF0LB_1RB1RG_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.
