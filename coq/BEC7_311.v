(* BEC7_311.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 311) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_311_00 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RD1RC_1LE1RA_1LF1LA_1RC0LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LG_0LD1LC_1RE1LA_1RF1RA_1LC0RF_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_311_01 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LB1RD_1RB0RF_1LA1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RC_1RB1LD_1LB0LF_1RA1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_311_02 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1LB0RF_1RG1RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1RB0LF_1LG1LE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_311_03 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RG0RF_0LD1RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LG0LF_0RD1LE_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_311_04 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RG0RF_1RE1RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LG0LF_1LE1LE_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_311_05 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RG0LD_1RA0LC_0RF1RE_1LB1RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_0LG0RD_1LA0RC_0LF1LE_1RB1LE_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_311_06 : ~halts (TM_from_str "1RB0RE_1RC0RC_0RD1RG_1RE0RF_1LF1RE_0LA0LF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LC_0LD1LG_1LE0LF_1RF1LE_0RA0RF_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_311_07 : ~halts (TM_from_str "1RB0RE_1RC1RG_1LC1RD_0RA0LE_0RG1LF_0LE0LF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_1RC1LD_0LA0RE_0LG1RF_0RE0RF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B F E [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_311_08 : ~halts (TM_from_str "1RB0RF_0RC0LF_1RD---_0LE0LD_1RA1LE_0RG1RF_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RF_1LD---_0RE0RD_1LA1RE_0LG1LF_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_311_09 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LA1RC_1RE1RD_0LC---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RD_1RA1LC_1LE1LD_0RC---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_311_10 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE1LB_1RB0LE_1RG1LB_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE1RB_1LB0RE_1LG1RB_1RA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_311_11 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD1RC_1LE0RD_0LF0LE_0RG1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD1LC_1RE0LD_0RF0RE_0LG1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_311_12 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_0RE---_1RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_0LE---_1LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_311_13 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RD0LC_0RE1RD_1LF1RA_1LC1LA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LG_1LD0RC_0LE1LD_1RF1LA_1RC1RA_---0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_311_14 : ~halts (TM_from_str "1RB0RF_1LC1LC_1LE0LD_1LC1LG_1RA1LB_1RA0RF_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat B F F (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_311_15 : ~halts (TM_from_str "1RB0RF_1LC1LG_0RE0LD_1LC0LD_0RA1RE_1RA---_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RG_0LE0RD_1RC0RD_0LA1LE_1LA---_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_311_16 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LD_0RE0LC_1LF1RD_1RA1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RD_0LE0RC_1RF1LD_1LA1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_311_17 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RD1RE_0RA1LG_1RA---_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LD1LE_0LA1RG_1LA---_1RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_311_18 : ~halts (TM_from_str "1RB0RF_1LC1RB_1RD0LC_0LD1LE_0RF0LC_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1LD0RC_0RD1RE_0LF0RC_1LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_311_19 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_0RB0LD_1LF0RA_0LG1RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_0LB0RD_1RF0LA_0RG1LA_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_311_20 : ~halts (TM_from_str "1RB0RF_1LC1RG_0RD0LC_0LB1RE_0RA---_1RA---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_0LD0RC_0RB1LE_0LA---_1LA---_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_311_21 : ~halts (TM_from_str "1RB0RF_1RC0LD_0RD0LA_1LA1RE_1RD---_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RD_0LD0RA_1RA1LE_1LD---_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_311_22 : ~halts (TM_from_str "1RB0RF_1RC0RC_0RD1RD_1RE0LB_1RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LC_0LD1LD_1LE0RB_1LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_311_23 : ~halts (TM_from_str "1RB0RF_1RC1RA_0LD1RD_0RA1LE_0LD0LE_0RG---_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LA_0RD1LD_0LA1RE_0RD0RE_0LG---_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_311_24 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD1RC_0RE0LD_1LF1RG_1LD1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LF_1RD1LC_0LE0RD_1RF1LG_1RD1LA_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
