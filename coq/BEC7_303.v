(* BEC7_303.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 303) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_303_00 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_0LC1LB_0RA---_1RB1RG_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE0RD_0RC1RB_0LA---_1LB1LG_1LA1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_303_01 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_0LC1LB_1RD1RA_0LE0RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_0RC1RB_1LD1LA_0RE0LG_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_303_02 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LC1LD_1RE0LD_0RG1RA_0LC---_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0RC1RD_1LE0RD_0LG1LA_0RC---_1LG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_303_03 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LC1LD_1RE0LD_0RG1RA_0LE---_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0RC1RD_1LE0RD_0LG1LA_0RE---_1LG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_303_04 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RD0LC_0LB1RE_1LB0RG_1LF0RB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_0LD0RC_0RB1LE_1RB0LG_1RF0LB_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_303_05 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LC_0RD1RE_0RA1LC_0LF0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RC_0LD1LE_0LA1RC_0RF0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_303_06 : ~halts (TM_from_str "1RB1RF_1LC1RC_0RD0LD_1LE0LA_0RA0LE_1RG---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LC_0LD0RD_1RE0RA_0LA0RE_1LG---_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_303_07 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RA_1RE1RD_1LF0RD_1RC0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LA_1LE1LD_1RF0LD_1LC0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_303_08 : ~halts (TM_from_str "1RB1RF_1RC0RC_1LD0LE_0RE0LD_1LC1RA_0RG---_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LC_1RD0RE_0LE0RD_1RC1LA_0LG---_0LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_303_09 : ~halts (TM_from_str "1RB1RF_1RC1LF_0LD0RC_0RB1LE_0LA0LB_1LB0LG_0LF---") c0.
Proof. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_303_10 : ~halts (TM_from_str "1RB1RF_1RC1RA_0LD0RD_1RA1LE_1RC0LE_0RG---_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LA_0RD0LD_1LA1RE_1LC0RE_0LG---_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_303_11 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LD0RB_1LA0LE_---0RD_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LD_1RD0LB_1RA0RE_---0LD_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_303_12 : ~halts (TM_from_str "1RB1RG_0LC---_0RD0LC_1LE1RF_1LC1RE_0LE0RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0LD0RC_1RE1LF_1RC1LE_0RE0LG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_303_13 : ~halts (TM_from_str "1RB1RG_0LC1RD_0LC1LA_0RE0RG_0RF1RE_1LG---_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LD_0RC1RA_0LE0LG_0LF1LE_1RG---_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_303_14 : ~halts (TM_from_str "1RB1RG_0LC1RE_1RB1LD_1LC0LF_0RE0RA_1RB0LD_0LE---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_303_15 : ~halts (TM_from_str "1RB1RG_0RC---_0RD0LC_1LE1RF_1LC1RE_0LC0RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_0LD0RC_1RE1LF_1RC1LE_0RC0LG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_303_16 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0LC_1LE0RD_0RA1RF_1LC1RF_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD0RC_1RE0LD_0LA1LF_1RC1LF_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_303_17 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RF_0LE0LB_1LF0LD_0RA1RC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD1LF_0RE0RB_1RF0RD_0LA1LC_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;0;0;1] [1;0;1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_303_18 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE1LD_0LC0LD_1RF0RB_---1RE_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE1RD_0RC0RD_1LF0LB_---1LE_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_303_19 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LC0LD_1RE1RB_0RF1RA_1LD1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0RC0RD_1LE1LB_0LF1LA_1RD1LF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_303_20 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LD1LC_0RE0LC_0RF---_1LA1RD_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LF_0RD1RC_0LE0RC_0LF---_1RA1LD_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_303_21 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RF_1LE1RD_0RC0LE_1LE0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LF_1RE1LD_0LC0RE_1RE0LG_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_303_22 : ~halts (TM_from_str "1RB1RG_1RC1RA_0LD0RC_0RF1LE_1RC0LE_1RA---_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_0RD0LC_0LF1RE_1LC0RE_1LA---_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_303_23 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RB_1RF0LE_0LD1LE_0RC1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LB_1LF0RE_0RD1RE_0LC1LA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_303_24 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RF_1RA1LE_1RC0LE_0RD1RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LF_1LA1RE_1LC0RE_0LD1LA_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
