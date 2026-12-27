(* BEC7_1292.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1292) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_1292_00 : ~halts (TM_from_str "1RB1RE_0LC1RC_0RE1LD_0LC0LD_1RF0RC_1RG0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1LC_0LE1RD_0RC0RD_1LF0LC_1LG0RE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F D D (@nil Sym) (@nil Sym) [0;0;1;0] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1292_01 : ~halts (TM_from_str "1RB1RE_0RC0LB_1RD---_1LB0RE_1LF0RA_1LG1RF_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0RB_1LD---_1RB0LE_1RF0LA_1RG1LF_0RB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1292_02 : ~halts (TM_from_str "1RB1RE_0RC0RE_0LC1RD_1LE---_0RA1LF_0LE1RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LE_0RC1LD_1RE---_0LA1RF_0RE1LG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1292_03 : ~halts (TM_from_str "1RB1RE_1LC---_1LF1RD_0LG0RE_1RC0RA_1LG1RF_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1RF1LD_0RG0LE_1LC0LA_1RG1LF_0LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1292_04 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0RD_1LB1RD_0RF1LF_1LG1RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0LD_1RB1LD_0LF1RF_1RG1LF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1292_05 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LC1LD_1RD0LA_1RF---_0RA1LG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_0RC1RD_1LD0RA_1LF---_0LA1RG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1292_06 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_0RA1LB_0RA0RF_---0LG_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_0LA1RB_0LA0LF_---0RG_0RG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1292_07 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LC_1RA0LB_0RF0RG_0LC0RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RC_1LA0RB_0LF0LG_0RC0LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1292_08 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD1RC_1LE0LD_0RA0RG_1LD---_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD1LC_1RE0RD_0LA0LG_1RD---_0LA0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1292_09 : ~halts (TM_from_str "1RB1RE_1RC---_0LC0LD_1RA1LD_1RF0RF_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_0RC0RD_1LA1RD_1LF0LF_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1292_10 : ~halts (TM_from_str "1RB1RE_1RC---_1RD1LD_0LA1RA_1LF0RG_0LF0LA_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD1RD_0RA1LA_1RF0LG_0RF0RA_0LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1292_11 : ~halts (TM_from_str "1RB1RF_0LC0LD_0LD1LB_1LE0LG_1RF1LE_0RA0RF_1RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1292_12 : ~halts (TM_from_str "1RB1RF_0LC1RG_---0LD_1LE1LD_1RA0LC_1RA0RF_0LF0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1292_13 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RC_0LD0LE_1RA1LE_0RG0LA_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LC_0RD0RE_1LA1RE_0LG0RA_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1292_14 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RC_0LE0LD_1RA1LE_1RD0RG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD1LC_0RE0RD_1LA1RE_1LD0LG_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1292_15 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD0LE_1LB1RD_0RF---_1RG0RA_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD0RE_1RB1LD_0LF---_1LG0LA_1LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1292_16 : ~halts (TM_from_str "1RB1RF_0RC0RF_1LD1RC_0LE0LD_1RA0RC_---0RG_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LF_1RD1LC_0RE0RD_1LA0LC_---0LG_1RB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1292_17 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1RE0LA_1RF---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1LE0RA_1LF---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1292_18 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LD1RA_1LE0LA_1RB0LE_0LC0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RD1LA_1RE0RA_1LB0RE_0RC0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1292_19 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LD1RA_1LE0LA_1RB0LE_1RB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RD1LA_1RE0RA_1LB0RE_1LB0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1292_20 : ~halts (TM_from_str "1RB1RF_1LB1RC_1RE0RD_1LA1RD_1LA---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB1LC_1LE0LD_1RA1LD_1RA---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1292_21 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LD0LC_1RE0RF_0RB0RD_0RA0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LA_1RD0RC_1LE0LF_0LB0LD_0LA0RG_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1292_22 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LD0LC_1RE1LG_1RF0LA_0RG---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_0RD0RC_1LE1RG_1LF0RA_0LG---_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=11 d1=1 *)
Lemma bec7_1292_23 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LD0LC_1RE0RG_1RA1RF_0RD---_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1RD0RC_1LE0LG_1LA1LF_0LD---_0LD0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1292_24 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0RD_0RE1LD_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1RD0LD_0LE1RD_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
