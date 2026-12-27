(* BEC7_1057.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1057) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1057_00 : ~halts (TM_from_str "1RB1RA_1LC1LB_0LE1LD_0LB1LG_1RF0LE_0RF0RA_---0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=11 *)
Lemma bec7_1057_01 : ~halts (TM_from_str "1RB1RA_1LC1LE_0RF1LD_1RE0LD_0LB0RA_---1RG_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_0LF1RD_1LE0RD_0RB0LA_---1LG_1LF0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1057_02 : ~halts (TM_from_str "1RB1RA_1LC1LE_1RF1LD_1RE0LD_0LB0RA_---1RG_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_1LF1RD_1LE0RD_0RB0LA_---1LG_1LF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1057_03 : ~halts (TM_from_str "1RB1RB_1LC0LG_0LE1LD_1LB---_1RF0LE_0RF0RA_0LB0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1057_04 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LF1LD_0LE---_0LB0LE_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_1057_05 : ~halts (TM_from_str "1RB1RB_1LC0RE_0LD0LC_1LE---_0RF0RG_1RA1RG_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_0RD0RC_1RE---_0LF0LG_1LA1LG_0LE0RB")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [1;0;0;0] [0;1;0;0] [1;0;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1057_06 : ~halts (TM_from_str "1RB1RB_1RC1LB_1RD0RE_1LA---_0RF1RE_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RB_1LD0LE_1RA---_0LF1LE_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1057_07 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RA_0LG0RE_1LF1RE_0LG0LF_1RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1RD1LA_0RG0LE_1RF1LE_0RG0RF_1LG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1057_08 : ~halts (TM_from_str "1RB1RC_0LB0LC_1RD1RF_1RE---_1RA1LA_1LB0RG_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RB0RC_1LD1LF_1LE---_1LA1RA_1RB0LG_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1057_09 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RA_1RE0LG_1LF0RE_0LF0LG_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LA_1LE0RG_1RF0LE_0RF0RG_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1057_10 : ~halts (TM_from_str "1RB1RC_0RC0RB_0LD0LF_1LE1LG_0LG1RF_1RB1LF_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat F B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1057_11 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1RG_1LD1RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1LG_1RD1LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1057_12 : ~halts (TM_from_str "1RB1RC_1LC0LB_0RA0RD_0RF0RE_1LB---_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RB_0LA0LD_0LF0LE_1RB---_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1057_13 : ~halts (TM_from_str "1RB1RC_1LC0LB_1RE0RD_1LB1RD_0LC1RF_0RG0LA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0RB_1LE0LD_1RB1LD_0RC1LF_0LG0RA_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1057_14 : ~halts (TM_from_str "1RB1RC_1RC1RE_1LD0RC_0LD1LA_0RF1RG_1LD1RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1LE_1RD0LC_0RD1RA_0LF1LG_1RD1LF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1057_15 : ~halts (TM_from_str "1RB1RD_0LC---_1RD1LC_1RA1RE_0LF1LF_1RG0LE_0RG1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1057_16 : ~halts (TM_from_str "1RB1RD_0LC0LB_1RA1LC_1LE0RE_---1RF_0RG1RF_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RB_1LA1RC_1RE0LE_---1LF_0LG1LF_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1057_17 : ~halts (TM_from_str "1RB1RD_0LC1RC_1RF1RD_1LE0RG_0LE0LC_1RA---_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC1LC_1LF1LD_1RE0LG_0RE0RC_1LA---_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1057_18 : ~halts (TM_from_str "1RB1RD_0RC---_1RD1LG_0LE0RD_0LA0LF_1RG---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1057_19 : ~halts (TM_from_str "1RB1RD_0RC1RC_1RD1LG_0LE0RD_0LA1LF_1LB---_1LC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1057_20 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RE1RA_1LB1RD_0RG1RF_0RE---_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RB_0LE1LA_1RB1LD_0LG1LF_0LE---_0RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_1057_21 : ~halts (TM_from_str "1RB1RD_1LC1RB_0RE0RD_1LF1RC_0LF1RA_1LG---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_0LE0LD_1RF1LC_0RF1LA_1RG---_1RB0RC")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat C G (@nil Sym) (@nil Sym) [1;0] [1;1] [1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1057_22 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LD0LC_0RA1LE_1LC0LF_0RF1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_1RD0RC_0LA1RE_1RC0RF_0LF1LG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1057_23 : ~halts (TM_from_str "1RB1RD_1RC---_0RD1RA_1LE1RC_0LF0RE_0LG0LE_1RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_0LD1LA_1RE1LC_0RF0LE_0RG0RE_1LG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1057_24 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LE_1LG0LF_1LE1LD_1RB---") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
