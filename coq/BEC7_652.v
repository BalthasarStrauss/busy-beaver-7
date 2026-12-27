(* BEC7_652.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 652) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_652_00 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LE1LD_0LE1RA_0RB0LD_1RC0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LD_1RE1RD_0RE1LA_0LB0RD_1LC0LG_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_652_01 : ~halts (TM_from_str "1RB0RF_1LC1LA_1LD1RC_0RE0LD_1LF1RG_1LD1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RA_1RD1LC_0LE0RD_1RF1LG_1RD1LA_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_652_02 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LD_0RE0LC_1LF1RG_1RA1RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RD_0LE0RC_1RF1LG_1LA1LE_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_652_03 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LD_1RE0LC_1LB0RG_1RA1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RD_1LE0RC_1RB0LG_1LA1LD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_652_04 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_0RG0RA_1LE1RA_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_0LG0LA_1RE1LA_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_652_05 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RE1RF_0RA1RE_1RA0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LE1LF_0LA1LE_1LA0LG_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_652_06 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD1RC_0RE0LD_0LB1RA_0RA0RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_1RD1LC_0LE0RD_0RB1LA_0LA0LG_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_652_07 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0RD_1RE1RD_1LE1LA_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1LD0LD_1LE1LD_1RE1RA_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_652_08 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD0RB_0RA0LE_0LD1LC_0RB1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RG_1RD0LB_0LA0RE_0RD1RC_0LB1LD_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_652_09 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RB_0LE0LD_1LA1LC_1RE1RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LB_0RE0RD_1RA1RC_1LE1LG_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_652_10 : ~halts (TM_from_str "1RB0RF_1RC0RD_0RD0LC_1LE1RA_1LC1RG_1RE0LB_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LD_0LD0RC_1RE1LA_1RC1LG_1LE0RB_---0LC")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [1;0;1;1] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_652_11 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD0RB_0RA0LE_0LD1LC_1RG1RD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD0LB_0LA0RE_0RD1RC_1LG1LD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_652_12 : ~halts (TM_from_str "1RB0RF_1RC1RC_0RD---_1LE1RD_1RA1LA_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LC_0LD---_1RE1LD_1LA1RA_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_652_13 : ~halts (TM_from_str "1RB0RF_1RC1RF_1RD1RG_1LE1RD_1LA0LE_0RA0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LF_1LD1LG_1RE1LD_1RA0RE_0LA0RG_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_652_14 : ~halts (TM_from_str "1RB0RG_0LB1RC_0RD1RF_1LE1RD_0LE1LA_0LD---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1LC_0LD1LF_1RE1LD_0RE1RA_0RD---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_652_15 : ~halts (TM_from_str "1RB0RG_0LB1RC_1LD1RF_1LE1RD_0RC0LE_1LE0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1LC_1RD1LF_1RE1LD_0LC0RE_1RE0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_652_16 : ~halts (TM_from_str "1RB0RG_0LC---_1LD1RC_0RE0LD_1LB0RF_1RA1RG_1RC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1RD1LC_0LE0RD_1RB0LF_1LA1LG_1LC0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_652_17 : ~halts (TM_from_str "1RB0RG_0LC1RC_1LD1RC_1LE0LD_0RF0LD_0RA1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LC_1RD1LC_1RE0RD_0LF0RD_0LA1LF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_652_18 : ~halts (TM_from_str "1RB0RG_0RC0LA_1LD0LC_1RE1LC_1RF0RE_1LB0RA_1LB---") c0.
Proof. solve_bec7_vm 1000%N 3%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_652_19 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD1RF_1LE0LF_1RB0LE_1RE1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LD_1RD1LF_1RE0RF_1LB0RE_1LE1LA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_652_20 : ~halts (TM_from_str "1RB0RG_0RC0RD_1RD0RG_1LE1RD_0LF0LE_0RA1RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LD_1LD0LG_1RE1LD_0RF0RE_0LA1LD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_652_21 : ~halts (TM_from_str "1RB0RG_0RC1RF_0RD1RA_1LE0RD_0LE1LA_0LC0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LF_0LD1LA_1RE0LD_0RE1RA_0RC0LA_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_652_22 : ~halts (TM_from_str "1RB0RG_1LC---_0LF0RD_1LF0RE_1RD1LE_1RA0LC_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0RF0LD_1RF0LE_1LD1RE_1LA0RC_1RD0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_652_23 : ~halts (TM_from_str "1RB0RG_1LC0RC_1LD1RC_0RE0LD_1LC1RF_1RE0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LC_1RD1LC_0LE0RD_1RC1LF_1LE0LA_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_652_24 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RF0LD_1LE---_0LC1LE_0RA1RD_0RF1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G (@nil Sym) (@nil Sym) [0;0;1] [0;0;1] 5000%N. Qed.
