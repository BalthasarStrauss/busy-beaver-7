(* BEC7_903.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 903) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_903_00 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_0RG0RF_0RG---_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_0LG0LF_0LG---_0RC1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_903_01 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0RB_1LF0LE_0LD1LC_0RB---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD0LB_1RF0RE_0RD1RC_0LB---_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_903_02 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD1RC_1LE0RC_1RA0LF_0LE1LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LG_1LD1LC_1RE0LC_1LA0RF_0RE1RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_903_03 : ~halts (TM_from_str "1RB1RB_1LC0LB_1LD1LA_1RE---_1RF1LE_0LG0RF_0RD1LC") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_903_04 : ~halts (TM_from_str "1RB1RB_1LC0RB_0RF0LD_1LE1RG_0RF0LE_1RB1RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LB_0LF0RD_1RE1LG_0LF0RE_1LB1LA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_903_05 : ~halts (TM_from_str "1RB1RB_1LC0RD_1LD0LC_1RE0RG_1RA1RF_0RD---_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LD_1RD0RC_1LE0LG_1LA1LF_0LD---_0LD0RB")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [1;0;0;0] [0;1;0;0] [1;1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_903_06 : ~halts (TM_from_str "1RB1RB_1LC0RE_0RD1RC_1LE1RA_1LF0RG_1RC0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_0LD1LC_1RE1LA_1RF0LG_1LC0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_903_07 : ~halts (TM_from_str "1RB1RB_1LC1RE_1LD1RC_0RB0LD_1LD0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LE_1RD1LC_0LB0RD_1RD0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_903_08 : ~halts (TM_from_str "1RB1RC_0LA---_1LD0RA_1LE1RD_1LF0LE_0RF1RG_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1RD0LA_1RE1LD_1RF0RE_0LF1LG_0LC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_903_09 : ~halts (TM_from_str "1RB1RC_0LA1RG_1RD1RB_1LE0RC_1LB0LF_0LE1LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LG_1LD1LB_1RE0LC_1RB0RF_0RE1RD_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_903_10 : ~halts (TM_from_str "1RB1RC_0LC1LF_0RD0LB_1RE0RA_1RF0LG_1LC0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC1RF_0LD0RB_1LE0LA_1LF0RG_1RC0LE_0RA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_903_11 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RA_1LE1RG_1LF1RE_0RD0LF_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LA_1RE1LG_1RF1LE_0LD0RF_1RF0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=101 *)
Lemma bec7_903_12 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD0RF_0RA0LE_1LF---_0LD0LF_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LG_1RD0LF_0LA0RE_1RF---_0RD0RF_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G F F [1;1] [0;0] [1;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_903_13 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1RC_---1RG_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1LC_---1LG_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_903_14 : ~halts (TM_from_str "1RB1RC_1LC---_1RD1RA_1LE0RG_0LE0LF_1LA0LA_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1LD1LA_1RE0LG_0RE0RF_1RA0RA_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_903_15 : ~halts (TM_from_str "1RB1RC_1LC1RA_1LD0LD_0RE0LC_0RF1RG_1RE1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LA_1RD0RD_0LE0RC_0LF1LG_1LE1LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_903_16 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RD0LC_0LE0RA_0RF1LB_1RB0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LF_1LD0RC_0RE0LA_0LF1RB_1LB0RG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_903_17 : ~halts (TM_from_str "1RB1RC_1LC1RG_1RF0LD_1LE0LA_0RA0LE_1RD0RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LG_1LF0RD_1RE0RA_0LA0RE_1LD0LF_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_903_18 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RF_0RC1LE_1RC0LE_0RG1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LF_0LC1RE_1LC0RE_0LG1LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_903_19 : ~halts (TM_from_str "1RB1RC_1RC1RE_1LD0RC_0LD1LA_0RF1RG_1LD1RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LE_1RD0LC_0RD1RA_0LF1LG_1RD1LF_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_903_20 : ~halts (TM_from_str "1RB1RC_1RC1RE_1LD0RC_0LD1LA_0RF1RG_1LD1RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LE_1RD0LC_0RD1RA_0LF1LG_1RD1LF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_903_21 : ~halts (TM_from_str "1RB1RC_1RC1RG_0RD1RA_1LE1RD_0LF0LE_1RB1LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LG_0LD1LA_1RE1LD_0RF0RE_1LB1RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_903_22 : ~halts (TM_from_str "1RB1RD_0LC---_1RA1LC_0RB0RE_0RF1RE_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC---_1LA1RC_0LB0LE_0LF1LE_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_903_23 : ~halts (TM_from_str "1RB1RD_0LC0RB_0RD1LC_0LE1LD_1RA0LF_---1LG_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_903_24 : ~halts (TM_from_str "1RB1RD_0RC---_0LD1LG_0RE0LC_1RF0RA_1RG0LD_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_0RD1RG_0LE0RC_1LF0LA_1LG0RD_1RD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
