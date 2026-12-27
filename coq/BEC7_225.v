(* BEC7_225.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 225) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_225_00 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LD1LB_1RE---_1RF0LE_0RF1RG_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_225_01 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RA1LD_1LC0LF_1RC0RE_0RA1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_225_02 : ~halts (TM_from_str "1RB0RE_1LC0LF_0RD1RC_1LE1RA_1LF1RG_0RD0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RF_0LD1LC_1RE1LA_1RF1LG_0LD0RB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_225_03 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA1LB_1LF0RF_1RG1LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA1RB_1RF0LF_1LG1RF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_225_04 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE0LC_1RA1RF_0LF1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE0RC_1LA1LF_0RF1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=0001 *)
Lemma bec7_225_05 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD0LC_1LE0LB_1RA0RF_0RE1LE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD0RC_1RE0RB_1LA0LF_0LE1RE_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_225_06 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD0LC_1RA0RF_1RD---_0RE0LA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD0RC_1LA0LF_1LD---_0LE0RA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_225_07 : ~halts (TM_from_str "1RB0RE_1RC---_0RD0RG_1RE0RF_1LF1RE_0LA0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0LD0LG_1LE0LF_1RF1LE_0RA0RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_225_08 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LC1RD_0RA0LE_0RG1LF_0LE0LF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LA_1RC1LD_0LA0RE_0LG1RF_0RE0RF_1LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B F E [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_225_09 : ~halts (TM_from_str "1RB0RF_0LC0RA_0RD0LC_1LE1RB_1LC1RE_---1RG_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LA_0LD0RC_1RE1LB_1RC1LE_---1LG_1LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_225_10 : ~halts (TM_from_str "1RB0RF_0LC0RE_0LD1LC_1RA0LC_1LD0RG_0RD---_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LE_0RD1RC_1LA0RC_1RD0LG_0LD---_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_225_11 : ~halts (TM_from_str "1RB0RF_0LC1RE_1RB1LD_1LC0LF_0RG0RA_1RB0LD_0RE---") c0.
Proof. solve_bec7_vm 500%N 4%nat D E B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_225_12 : ~halts (TM_from_str "1RB0RF_0RC---_0LC0LD_1RE1LD_1LF1RA_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_0RC0RD_1LE1RD_1RF1LA_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_225_13 : ~halts (TM_from_str "1RB0RF_0RC0LF_1LD0RB_0LD1LE_1RA0LG_1RA1RB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RF_1RD0LB_0RD1RE_1LA0RG_1LA1LB_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_225_14 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_1RE0LD_0LC---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_1LE0RD_0RC---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_225_15 : ~halts (TM_from_str "1RB0RF_0RC1LE_1RD1RA_1LB1RF_0LB---_1LG0RF_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RE_1LD1LA_1RB1LF_0RB---_1RG0LF_0RG0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_225_16 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0LF_1LE0RB_1RB0LE_0RG---_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0RF_1RE0LB_1LB0RE_0LG---_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_225_17 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD0RA_1LE0LD_1RB0LE_1LD1RG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LB_1RD0LA_1RE0RD_1LB0RE_1RD1LG_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_225_18 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_1RE1LC_1LD---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_1LE1RC_1RD---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_225_19 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RE_1RE---_0LE1RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LE_1LE---_0RE1LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_225_20 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC1LD_1RD1RE_1RA1LE_---1RG_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC1RD_1LD1LE_1LA1RE_---1LG_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_225_21 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LD1RC_0RE0LD_0LB1RA_0RA0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LD_1RD1LC_0LE0RD_0RB1LA_0LA0LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_225_22 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_0LB0RE_1LF0RC_1RG0RB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_0LD0RC_0RB0LE_1RF0LC_1LG0LB_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_225_23 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RD1RE_1LF1LC_1RA1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LD1LE_1RF1RC_1LA1LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=10 *)
Lemma bec7_225_24 : ~halts (TM_from_str "1RB0RF_1RC---_0LD1LE_1RF0LC_1LD0RG_1RE0RA_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_0RD1RE_1LF0RC_1RD0LG_1LE0LA_1LE0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat E D C [1] [0] [1;0] [1;0] 5000%N. Qed.
