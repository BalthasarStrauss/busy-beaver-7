(* BEC7_141.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 141) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_141_00 : ~halts (TM_from_str "1RB0LA_1LC1RE_0RD0LC_1LA1RD_0RG0RF_1LC---_1RG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_0LD0RC_1RA1LD_0LG0LF_1RC---_1LG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_141_01 : ~halts (TM_from_str "1RB0LA_1RC1RD_1LD1LF_1RB0RE_0RG0LF_1LA0RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LD_1RD1RF_1LB0LE_0LG0RF_1RA0LF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_141_02 : ~halts (TM_from_str "1RB0LB_0LC1LE_1LD1RC_---1LA_0LF1LE_1RG0LF_0RG1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_141_03 : ~halts (TM_from_str "1RB0LB_0RC1LA_1RD---_1LB0RE_1RF1LE_1LG0RF_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RA_1LD---_1RB0LE_1LF1RE_1RG0LF_0RG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_141_04 : ~halts (TM_from_str "1RB0LB_0RC1LA_1RD0LC_1LB0RE_1RF0RG_---1LD_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RA_1LD0RC_1RB0LE_1LF0LG_---1RD_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_141_05 : ~halts (TM_from_str "1RB0LB_0RC1RE_1RD---_0RE0RA_1LF0RD_0LF1LG_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LE_1LD---_0LE0LA_1RF0LD_0RF1RG_0RB1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_141_06 : ~halts (TM_from_str "1RB0LB_1LC0RA_0LC0LD_1LE0LG_1RF1LE_0RA0RF_0RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=01 d1=1 *)
Lemma bec7_141_07 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LE1LD_1LC1RG_1RF0LE_0RF1RD_---1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F D [0;1] [1;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_141_08 : ~halts (TM_from_str "1RB0LB_1LC1LB_0LD1LA_0LE---_1RF0LE_0RF0RG_1LC1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_141_09 : ~halts (TM_from_str "1RB0LB_1LC1LG_0LD1LB_1RE0LD_0RE0RF_0LA1RE_0RA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_141_10 : ~halts (TM_from_str "1RB0LB_1LC1RB_---1LD_1LA0RE_1LG1RF_1RE1RD_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LB_---1RD_1RA0LE_1RG1LF_1LE1LD_0RF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_141_11 : ~halts (TM_from_str "1RB0LB_1RC0LG_1RD1LC_1RE0RD_0LF1LA_---1LD_---1LB") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_141_12 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD0LF_1LA1LE_---1LB_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_141_13 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LD0LA_1RE1LC_1RG0RF_1RD0RE_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_141_14 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RF_0RG1LE_1RC0LE_0RG0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LF_0LG1RE_1LC0RE_0LG0RD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=11 *)
Lemma bec7_141_15 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LD0RB_1LE0RG_1RF---_1LA0LG_0RD1LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_141_16 : ~halts (TM_from_str "1RB0LC_0LC0LG_1LD1LB_1RE1LD_0RF0RE_0LA1RE_1RF---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_141_17 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD1RA_1LB0RG_0LB1LF_0RD---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD1LA_1RB0LG_0RB1RF_0LD---_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_141_18 : ~halts (TM_from_str "1RB0LC_0RC0RF_1LD0LG_1RE1LD_1LA0RE_0LE0LB_---1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_141_19 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LA_1RE0RF_1RB1RC_1LA1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RA_1LE0LF_1LB1LC_1RA1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_141_20 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD0LF_1LE---_1LF1LC_0RB1LE_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LG_1RD0RF_1RE---_1RF1RC_0LB1RE_1LA0LB")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [1;1;0] [0;1;0] [1;1;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_141_21 : ~halts (TM_from_str "1RB0LC_1LC0LD_0LG0LD_0RE0RD_1RF---_0RB1RD_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RD_0RG0RD_0LE0LD_1LF---_0LB1LD_0LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_141_22 : ~halts (TM_from_str "1RB0LC_1LC1LF_0RD0LC_1LB1LE_1RF0RE_1RA0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1RF_0LD0RC_1RB1RE_1LF0LE_1LA0LG_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A C (@nil Sym) (@nil Sym) [1;1;0;0] [0;1;0;0] [1;1;1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_141_23 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LA1LD_1LA0RG_1LD1RF_---0RA_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LE_0RA1RD_1RA0LG_1RD1LF_---0LA_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_141_24 : ~halts (TM_from_str "1RB0LC_1RC0LE_0RD1RA_1LA---_0LB1LF_1LB0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RE_0LD1LA_1RA---_0RB1RF_1RB0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
