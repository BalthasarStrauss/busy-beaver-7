(* BEC7_1236.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1236) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1236_00 : ~halts (TM_from_str "1RB0RE_1RC1RG_1LC0RD_1LA1RD_1LF1RE_0LA0LF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LG_1RC0LD_1RA1LD_1RF1LE_0RA0RF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1236_01 : ~halts (TM_from_str "1RB0RF_0LC1LC_1LD1RC_1LE0LD_0RF0LD_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RC_1RD1LC_1RE0RD_0LF0RD_1LA1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1236_02 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RE_1LB1RD_1LD0RA_---1RG_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1LE_1RB1LD_1RD0LA_---1LG_1LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1236_03 : ~halts (TM_from_str "1RB0RF_0RC1RC_0RD---_1LD1RE_0LA1RE_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LC_0LD---_1RD1LE_0RA1LE_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1236_04 : ~halts (TM_from_str "1RB0RF_0RC1RD_0LD---_0LE0LD_1RA1LE_0RG1RF_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_0RD---_0RE0RD_1LA1RE_0LG1LF_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1236_05 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1LE---_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1RE---_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1236_06 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RE_1LC---_1LA1RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LE_1RC---_1RA1LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1236_07 : ~halts (TM_from_str "1RB0RF_1LC---_0RD0LC_1LE1RA_1LC1RE_1RD0RG_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LD0RC_1RE1LA_1RC1LE_1LD0LG_0RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1236_08 : ~halts (TM_from_str "1RB0RF_1LC---_0RD0LC_1LE1RA_1LC1RE_1RD0RG_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LD0RC_1RE1LA_1RC1LE_1LD0LG_1LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1236_09 : ~halts (TM_from_str "1RB0RF_1LC0LG_0LD1LB_1RE1LD_0RA0RE_0LF1RA_0LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1236_10 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LC0LD_1RA1LD_0RB1LG_1RE1RF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_0RC0RD_1LA1RD_0LB1RG_1LE1LF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1236_11 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE0RG_0LF0LC_1RC0RD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE0LG_0RF0RC_1LC0LD_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1236_12 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_1RE0LC_0LE0RF_1RG---_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_1LE0RC_0RE0LF_1LG---_1LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1236_13 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1RC_1LA0LD_0RA0RG_0RA0LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1LC_1RA0RD_0LA0LG_0LA0RC_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1236_14 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LE1LD_1RC0LB_1RA1LG_0LD0RA_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1236_15 : ~halts (TM_from_str "1RB0RF_1RC0RE_1RD0RB_0LB---_1RF1LA_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LE_1LD0LB_0RB---_1LF1RA_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1236_16 : ~halts (TM_from_str "1RB0RF_1RC1LE_1RD0RE_0LC---_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1RE_1LD0LE_0RC---_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1236_17 : ~halts (TM_from_str "1RB0RF_1RC1RE_1LD1RC_1LA0LD_0RA0RG_0RA0LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LE_1RD1LC_1RA0RD_0LA0LG_0LA0RC_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1236_18 : ~halts (TM_from_str "1RB0RG_0LC1RD_1LA0LC_0RE---_1LF1RE_1RA1LA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LD_1RA0RC_0LE---_1RF1LE_1LA1RA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1236_19 : ~halts (TM_from_str "1RB0RG_0RC0LB_1LD0RE_1LB1RD_---1LF_1RA1RG_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RB_1RD0LE_1RB1LD_---1RF_1LA1LG_1LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1236_20 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0RA_1RE0LG_1LB0RD_0LB1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD0LA_1LE0RG_1RB0LD_0RB1RE_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1236_21 : ~halts (TM_from_str "1RB0RG_0RC0RD_1RD1LF_1LE1RD_0LF0LE_0RA1RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LD_1LD1RF_1RE1LD_0RF0RE_0LA1LD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1236_22 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RF_1LE1RG_1RB0LE_---0LD_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LF_1RE1LG_1LB0RE_---0RD_1LA0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1236_23 : ~halts (TM_from_str "1RB0RG_0RC1RC_0RD---_1LE1RD_0LF0LE_1RA1LF_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LC_0LD---_1RE1LD_0RF0RE_1LA1RF_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1236_24 : ~halts (TM_from_str "1RB0RG_0RC1RC_1RD---_1LE0RD_0LE0LF_1RA1LF_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LC_1LD---_1RE0LD_0RE0RF_1LA1RF_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
