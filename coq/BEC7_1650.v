(* BEC7_1650.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1650) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1650_00 : ~halts (TM_from_str "1RB0RF_0RC1LF_0RD---_0LD0LE_1RA1LE_1RG1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RF_0LD---_0RD0RE_1LA1RE_1LG1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1650_01 : ~halts (TM_from_str "1RB0RF_0RC1RF_0LD---_0LE0LD_1RA1LE_0RG1RF_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LF_0RD---_0RE0RD_1LA1RE_0LG1LF_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1650_02 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC0LD_1RE1RB_1RA1RG_1LD1RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC0RD_1LE1LB_1LA1LG_1RD1LF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1650_03 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1LE_1RA0RG_---1RE_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1RE_1LA0LG_---1LE_0RE0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1650_04 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_---0RA_0RG1RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_---0LA_0LG1LA_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1650_05 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_---0RA_1RG1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_---0LA_1LG1LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1650_06 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_1RG0RA_1LC1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_1LG0LA_1RC1LA_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1650_07 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_1RG0RA_1LC1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_1LG0LA_1RC1LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1650_08 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LE1LD_1LE1LB_1RA0LC_0RA1RE_---1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1650_09 : ~halts (TM_from_str "1RB0RF_1RC1LA_1RD0RE_0LC---_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RA_1LD0LE_0RC---_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_1650_10 : ~halts (TM_from_str "1RB0RF_1RC1RA_0LD1RD_0RA1LE_0LD0LE_1RG1RB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LA_0RD1LD_0LA1RE_0RD0RE_1LG1LB_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1650_11 : ~halts (TM_from_str "1RB0RF_1RC1RE_1RD0RB_0LE---_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LE_1LD0LB_0RE---_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_1650_12 : ~halts (TM_from_str "1RB0RG_0LC---_1RA0LD_1RA1LE_1LF1RE_1LD0LC_1RC0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1650_13 : ~halts (TM_from_str "1RB0RG_0LC0LB_1RE0RD_1LB1RD_0RF1RA_1LC1RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0RB_1LE0LD_1RB1LD_0LF1LA_1RC1LF_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1650_14 : ~halts (TM_from_str "1RB0RG_0LC1LC_1LD1RC_1LE0LD_0RE1RF_0RA0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RC_1RD1LC_1RE0RD_0LE1LF_0LA0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=011 *)
Lemma bec7_1650_15 : ~halts (TM_from_str "1RB0RG_0RC0RG_1RD0LD_1LE0LC_0LF1LC_1RA---_0RA1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1650_16 : ~halts (TM_from_str "1RB0RG_0RC1RA_0RD1RF_1LE0RD_0LE1LA_1RB---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LA_0LD1LF_1RE0LD_0RE1RA_1LB---_1LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1650_17 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1LF_1LE1RF_1RB0LE_0RD1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1RF_1RE1LF_1LB0RE_0LD1LA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1650_18 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RD_1LE0LF_1RB0LE_1RA1RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LD_1RE0RF_1LB0RE_1LA1LF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1650_19 : ~halts (TM_from_str "1RB0RG_0RC1RE_1RD---_1LE1RD_0LF0LE_1RA1LF_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LE_1LD---_1RE1LD_0RF0RE_1LA1RF_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1650_20 : ~halts (TM_from_str "1RB0RG_0RC1RG_0LD---_0RE0LD_1LF1RA_1LD1RF_1RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LG_0RD---_0LE0RD_1RF1LA_1RD1LF_1LF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1650_21 : ~halts (TM_from_str "1RB0RG_1LC---_0RD1RC_1LE0RA_1LF0LB_0LB0LF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0LD1LC_1RE0LA_1RF0RB_0RB0RF_0RA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1650_22 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LD1RC_0RE0LD_0LC1RF_0RA1LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RF_1RD1LC_0LE0RD_0RC1LF_0LA1RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=11 d1=1 *)
Lemma bec7_1650_23 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD1RC_0RE0LD_0LC1LA_1RA0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD1LC_0LE0RD_0RC1RA_1LA0RB_0LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1650_24 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_0RE0LF_1RD1RF_0RA0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_0LE0RF_1LD1LF_0LA0RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
