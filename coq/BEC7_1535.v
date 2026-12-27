(* BEC7_1535.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1535) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1535_00 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_0LE1RG_0LA0LE_1LE1RF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_0RE1LG_0RA0RE_1RE1LF_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1535_01 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1RE1LC_1LB---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1LE1RC_1RB---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1535_02 : ~halts (TM_from_str "1RB0RF_1LC0LE_1LD1RC_0RB0LD_1LF0RB_1RG1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RE_1RD1LC_0LB0RD_1RF0LB_1LG1LA_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_1535_03 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_0LC0LG_0RF0LF_1RA0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LA_1LE0RD_0RC0RG_0LF0RF_1LA0LA_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_1535_04 : ~halts (TM_from_str "1RB0RF_1LC1LC_1LE0LD_1LC1LG_1RF1LB_1RA0RF_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat B F F (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1535_05 : ~halts (TM_from_str "1RB0RF_1LC1LE_0RG0LD_1RA0LC_1LB1RF_0RE1RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_0LG0RD_1LA0RC_1RB1LF_0LE1LF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1535_06 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LD1RC_0RB0LD_1RA0RG_0LA1RE_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RE_1RD1LC_0LB0RD_1LA0LG_0RA1LE_---0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1535_07 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LD0LC_0RD1RE_0RA0LG_1RA---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RG_1RD0RC_0LD1LE_0LA0RG_1LA---_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1535_08 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_0RG0RA_1RG1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_0LG0LA_1LG1LA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1535_09 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_1RC0RA_0RG1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_1LC0LA_0LG1LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1535_10 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RA_0LG0LE_1LA0LE_1RC1LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LA_0RG0RE_1RA0RE_1LC1RC_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1535_11 : ~halts (TM_from_str "1RB0RF_1RC1LB_0LD0RC_0RB1LE_0LF0RA_1LB0LG_1LF---") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1535_12 : ~halts (TM_from_str "1RB0RG_0LC0RA_0LD0RB_1RE0LC_1LF1RA_1LD1LF_---0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1535_13 : ~halts (TM_from_str "1RB0RG_0RC---_0LD1RG_0RE0LD_1LF1RA_1LD1RF_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_0RD1LG_0LE0RD_1RF1LA_1RD1LF_1LE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1535_14 : ~halts (TM_from_str "1RB0RG_0RC---_0RD1RG_1LE1RA_1LF1RE_0RD0LF_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC---_0LD1LG_1RE1LA_1RF1LE_0LD0RF_1RE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1535_15 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RF_1LE0RE_1RB0LE_0LD1RA_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LF_1RE0LE_1LB0RE_0RD1LA_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1535_16 : ~halts (TM_from_str "1RB0RG_0RC1RG_0RD---_1LE1RD_0LF0LE_1RA1LF_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LG_0LD---_1RE1LD_0RF0RE_1LA1RF_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1535_17 : ~halts (TM_from_str "1RB0RG_1LC0LA_0RA1RD_1LE1RD_0RF0LE_0LD1RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RA_0LA1LD_1RE1LD_0LF0RE_0RD1LC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1535_18 : ~halts (TM_from_str "1RB0RG_1LC0LE_0RD0LC_1LB1RD_1LG1RF_1RA---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RE_0LD0RC_1RB1LD_1RG1LF_1LA---_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1535_19 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RD1LB_1RE0RD_1LB0RD_0LA0LG_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1535_20 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RA0LD_0LC1LE_1RF1LD_---0RD_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LA0RD_0RC1RE_1LF1RD_---0LD_1RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1535_21 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RE0LD_0LC1LB_1RB0RF_---0LC_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LE0RD_0RC1RB_1LB0LF_---0RC_0RC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1535_22 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LC1LD_1RD1RE_1LB1LF_1LC0RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0RC1RD_1LD1LE_1RB1RF_1RC0LF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1535_23 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_0LE0RA_1RE0RF_1LD1RF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_0RE0LA_1LE0LF_1RD1LF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1535_24 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_0RE1RB_1RD0RF_1RA---_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_0LE1LB_1LD0LF_1LA---_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
