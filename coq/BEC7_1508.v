(* BEC7_1508.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1508) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1508_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_1RF0RG_1LA0RB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_1LF0LG_1RA0LB_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1508_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_1RF0RG_1LD0RB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_1LF0LG_1RD0LB_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1508_02 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RG0LA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LG0RA_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1508_03 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA1LD_1LC0LD_0RG1RF_0LB---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_0LA1RD_1RC0RD_0LG1LF_0RB---_1LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1508_04 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0LG_1RE0RA_1RF0LC_1LC0RE_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_0LD0RG_1LE0LA_1LF0RC_1RC0LE_0RC1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1508_05 : ~halts (TM_from_str "1RB1RC_0LA---_1LD0RA_1LE1RD_0RF0LE_1LG1RG_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1RD0LA_1RE1LD_0LF0RE_1RG1LG_1RE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1508_06 : ~halts (TM_from_str "1RB1RC_0LA0RC_0RD---_1RE1RC_1LF1RE_0LG0LF_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LC_0LD---_1LE1LC_1RF1LE_0RG0RF_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1508_07 : ~halts (TM_from_str "1RB1RC_0LA1RF_1LD0LC_0RF1RE_1LC1RE_0RB1RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LF_1RD0RC_0LF1LE_1RC1LE_0LB1LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1508_08 : ~halts (TM_from_str "1RB1RC_0LC0RF_0RC1LD_0LE1LB_1RA---_1RA0LG_1LF0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1508_09 : ~halts (TM_from_str "1RB1RC_0RC---_0LD1RA_1RE0RF_1LD1RB_1LG1RF_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_0RD1LA_1LE0LF_1RD1LB_1RG1LF_1RD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_1508_10 : ~halts (TM_from_str "1RB1RC_0RC1RG_1RD0RB_1LE1LF_0RF0LE_0LG1RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LG_1LD0LB_1RE1RF_0LF0RE_0RG1LA_1RE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1508_11 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RE1RF_0LA1RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LE1LF_0RA1LG_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1508_12 : ~halts (TM_from_str "1RB1RC_1LB1RC_1RD1LC_---0RE_0RF1RE_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RB1LC_1LD1RC_---0LE_0LF1LE_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1508_13 : ~halts (TM_from_str "1RB1RC_1LC0RB_0LD1LC_1RA1LE_1LF0RA_1RC0LG_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1508_14 : ~halts (TM_from_str "1RB1RD_0LB0LC_1RA1LC_1LA0RE_1RF1RE_0RG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB0RC_1LA1RC_1RA0LE_1LF1LE_0LG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1508_15 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA1LC_1LE0RE_0RF1RE_0RG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA1RC_1RE0LE_0LF1LE_0LG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1508_16 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RA1LC_---0RE_0RF1RE_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RE_1LA1RC_---0LE_0LF1LE_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1508_17 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0RA_0RE1RD_1LF0RE_0LF0LG_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_1LD0LA_0LE1LD_1RF0LE_0RF0RG_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1508_18 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LA0RC_1LE0LB_1RG0LF_---1LD_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1508_19 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA1RF_1LE0RD_0LE0LA_---0RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA1LF_1RE0LD_0RE0RA_---0LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1508_20 : ~halts (TM_from_str "1RB1RD_1RC0RE_0LA0RC_1LB1RG_0LC1LF_1LD1LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1508_21 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD0LC_0RA1RE_1LC1RE_0RG---_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_1RD0RC_0LA1LE_1RC1LE_0LG---_0RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1508_22 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1RF_1LG1RF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1LF_1RG1LF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1508_23 : ~halts (TM_from_str "1RB1RD_1RC1RE_0LC1LA_1LC0RD_0RF1RG_1LC1RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LE_0RC1RA_1RC0LD_0LF1LG_1RC1LF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1508_24 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RB_0RA1LF_1LF1RE_0LD0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD1LB_0LA1RF_1RF1LE_0RD0RF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
