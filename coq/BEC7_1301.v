(* BEC7_1301.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1301) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1301_00 : ~halts (TM_from_str "1RB0RF_0RC---_0RD0LC_1LE1RA_1LC1RE_1LE0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_0LD0RC_1RE1LA_1RC1LE_1RE0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1301_01 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_1LE---_1RE1LC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_1RE---_1LE1RC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1301_02 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_1RE---_1LC0LE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_1LE---_1RC0RE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1301_03 : ~halts (TM_from_str "1RB0RF_0RC1LA_1LD---_1LE1LG_1RA0LD_0RA1RE_0LE1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1301_04 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC1LD_1RE1RF_1RG0LA_1RD0LE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC1RD_1LE1LF_1LG0RA_1LD0RE_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1301_05 : ~halts (TM_from_str "1RB0RF_1LC1RB_0LD0LC_0RE1LG_1RD0RF_1RA---_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0RD0RC_0LE1RG_1LD0LF_1LA---_0LB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1301_06 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_---0RA_1RG1RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_---0LA_1LG1LA_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1301_07 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_1RE0LE_1LD1LA_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_1LE0RE_1RD1RA_1LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1301_08 : ~halts (TM_from_str "1RB0RF_1RC0LA_0RD0RG_1RE---_0LA0LE_1LE1RF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RA_0LD0LG_1LE---_0RA0RE_1RE1LF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1301_09 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD1RA_0RB1LE_1LD0LE_1LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD1LA_0LB1RE_1RD0RE_1RD0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1301_10 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD1RG_1LE1RD_1LA0LE_0RA0LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LF_1RD1LG_1RE1LD_1RA0RE_0LA0RD_1RE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1301_11 : ~halts (TM_from_str "1RB0RG_0LB1LC_1RD1LB_1RF0RE_0RD1RA_0LC0RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1RC_1LD1RB_1LF0LE_0LD1LA_0RC0LF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;0] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1301_12 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0RF_1LE1RG_0RF0LE_1LD1RA_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_1RD0LF_1RE1LG_0LF0RE_1RD1LA_1LD0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1301_13 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RD_1LE1RA_1RF0LE_0RC1RB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LD_1RE1LA_1LF0RE_0LC1LB_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1301_14 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0RD_0LF1LE_1LF0RC_1RG0LD_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1LE0LD_0RF1RE_1RF0LC_1LG0RD_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1301_15 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RE0LD_0LC1LB_1LE1RF_---1RB_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LE0RD_0RC1RB_1RE1LF_---1LB_0RC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1301_16 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_1RE1LF_0RF0RC_1RB0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RC_1LE1RF_0LF0LC_1LB0RD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1301_17 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_0RE1RB_1RD1RF_0LA---_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_0LE1LB_1LD1LF_0RA---_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1301_18 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_0LB0RE_1RF1LG_0LE0RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_0RB0LE_1LF1RG_0RE0LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1301_19 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_0LB1RE_0RF1LB_0RE0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_0RB1LE_0LF1RB_0LE0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1301_20 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RA1RD_1LE1RD_1LF0LE_0RB0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LC_0LA1LD_1RE1LD_1RF0RE_0LB0RE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1301_21 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RD0LC_1LB1RE_0RF1RE_1RB0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LF_0LD0RC_1RB1LE_0LF1LE_1LB0LA_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1301_22 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1RC_1RE0LD_1LE1LF_1RF0LB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1LC_1LE0RD_1RE1RF_1LF0RB_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1301_23 : ~halts (TM_from_str "1RB0RG_1RC1LD_0LD0RE_0LE1LB_1RF0LB_1RG---_1LF0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat D G A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1301_24 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0RC_0LD0LE_1RA1RC_---1LA_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0LC_0RD0RE_1LA1LC_---1RA_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
