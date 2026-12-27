(* BEC7_660.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 660) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_660_00 : ~halts (TM_from_str "1RB1RF_0LC0RE_1RG1LD_1RB0LD_1RF0RE_1RA1RC_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LE_1LG1RD_1LB0RD_1LF0LE_1LA1LC_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_660_01 : ~halts (TM_from_str "1RB1RF_0LC0RG_1RA0RD_1LE1RD_1LC0LE_1LA0RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LG_1LA0LD_1RE1LD_1RC0RE_1RA0LB_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_660_02 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1RC_0LE0LD_1RA0RC_0RG---_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1LC_0RE0RD_1LA0LC_0LG---_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_660_03 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0RF_1LE0LG_1RF0LB_1RC0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0LF_1RE0RG_1LF0RB_1LC0RA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_660_04 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA1RC_1RE0LD_1LA---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA1LC_1LE0RD_1RA---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_660_05 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD1RC_0LE0LD_1RA1LE_1RD0RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LG_1RD1LC_0RE0RD_1LA1RE_1LD0LB_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_660_06 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD1RA_1LE0RA_1RB0LE_0LC0RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD1LA_1RE0LA_1LB0RE_0RC0LD_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_660_07 : ~halts (TM_from_str "1RB1RF_1LC---_1RD0LC_0RE1RD_1LB1RA_1RD0RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1LD0RC_0LE1LD_1RB1LA_1LD0LG_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_660_08 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RE0LD_0LC1LB_1RB1RA_0RE0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RA_1LE0RD_0RC1RB_1LB1LA_0LE0LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_660_09 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LC1LA_1LE1RD_1RB0LC_1LC0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LD_0RC1RA_1RE1LD_1LB0RC_1RC0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_660_10 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LD1RC_0RB0LD_1RA1LF_1RG0LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_1RD1LC_0LB0RD_1LA1RF_1LG0RB_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_660_11 : ~halts (TM_from_str "1RB1RF_1RC---_0RD0LC_0LE1RE_0RF0RF_1LG0RA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_0LD0RC_0RE1LE_0LF0LF_1RG0LA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_660_12 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0LG_0RE0LD_1LC1RA_0RB---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD0RG_0LE0RD_1RC1LA_0LB---_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_660_13 : ~halts (TM_from_str "1RB1RF_1RC1RA_1RD0LF_1RE1LD_1LA0RE_0LG1LC_---1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_660_14 : ~halts (TM_from_str "1RB1RG_0LB0LC_1RD1LC_1RA0RE_1RF1RE_1LB0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB0RC_1LD1RC_1LA0LE_1LF1LE_1RB0LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_660_15 : ~halts (TM_from_str "1RB1RG_0LC1RF_---0LD_0LE1LG_1LA1LE_1LA0RF_1RE1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_660_16 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC1LB_0RF1LA_1RA---_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC1RB_0LF1RA_1LA---_1LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_660_17 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC1RF_1LB0RD_1LA---_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC1LF_1RB0LD_1RA---_0RB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_660_18 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RE0LD_0LC1LB_1RF1RG_1LD---_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_1LE0RD_0RC1RB_1LF1LG_1RD---_1LB1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_660_19 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RB0LD_0LE1LB_1RC0LD_1RB1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LB0RD_0RE1RB_1LC0RD_1LB1LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_660_20 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_0LC1LB_1RB1RD_1RB1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LE0RD_0RC1RB_1LB1LD_1LB1LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=1010 *)
Lemma bec7_660_21 : ~halts (TM_from_str "1RB1RG_1LC0RG_---0LD_1LE0LG_1RF1LB_1LG1LF_1RA1RB") c0.
Proof. solve_becpos7_vm 1000%N 0%nat C A (@nil Sym) (@nil Sym) [1;0;1;1] [1;0;1;0] [1;1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_660_22 : ~halts (TM_from_str "1RB1RG_1LC1RB_0RD0LC_0LE1RF_1LC1RA_0RA---_1LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0LD0RC_0RE1LF_1RC1LA_0LA---_1RG0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_660_23 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD0RA_1RF1LE_0LE1LD_1RC0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD0LA_1LF1RE_0RE1RD_1LC0LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_660_24 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD0RC_0RG0LE_---1LF_1LA0LF_1LD0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
