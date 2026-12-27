(* BEC7_373.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 373) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_373_00 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RD_0RF0RE_1LD1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA1LD_0LF0LE_1RD1LG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_373_01 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD0LE_1LA0RD_0RF---_0RD---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_0RD0RE_1RA0LD_0LF---_0LD---_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_373_02 : ~halts (TM_from_str "1RB0LA_1LB1LC_0RD0LF_1RE1RD_1LF0RG_---1LA_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB1RC_0LD0RF_1LE1LD_1RF0LG_---1RA_0LD1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_373_03 : ~halts (TM_from_str "1RB0LA_1LC---_1RG0LD_0RE0RD_1RF0LF_0LG1RD_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_1LG0RD_0LE0LD_1LF0RF_0RG1LD_1RA1LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_373_04 : ~halts (TM_from_str "1RB0LA_1LC0LF_1LA1LD_0LE1RG_0RF1LA_0RD---_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RF_1RA1RD_0RE1LG_0LF1RA_0LD---_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A D [1;0] [1;1] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_373_05 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LE0LD_1LA1RG_0RD1RF_0LG---_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LB_0RE0RD_1RA1LG_0LD1LF_0RG---_1LD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_373_06 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LE0RD_1RF0LE_1LA1RE_1RC0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1RE0LD_1LF0RE_1RA1LE_1LC0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_373_07 : ~halts (TM_from_str "1RB0LA_1RC1LD_0RD0RE_1LB0LD_1RF0RC_1RG---_1LA1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat D E C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_373_08 : ~halts (TM_from_str "1RB0LA_1RC1RB_1LD0LE_---1LA_1RB0RF_1RG0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LB_1RD0RE_---1RA_1LB0LF_1LG0LA_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_373_09 : ~halts (TM_from_str "1RB0LA_1RC1RF_0RD1RC_1LE1RF_1LA---_1LA0RG_0RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LF_0LD1LC_1RE1LF_1RA---_1RA0LG_0LF0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_373_10 : ~halts (TM_from_str "1RB0LB_0RC1LA_1RD0LC_1LB0RE_0RF0RG_---0RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RA_1LD0RC_1RB0LE_0LF0LG_---0LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_373_11 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LE1LD_0RA0LG_0RF0LA_0LB1RF_1RB---") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [1] [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_373_12 : ~halts (TM_from_str "1RB0LB_1LC1LB_1RE0LD_0LC---_0RE0RF_1LG1RF_1RF1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=11 *)
Lemma bec7_373_13 : ~halts (TM_from_str "1RB0LB_1RC---_0RD0RC_1RE1RD_1LF0RE_0RA1LG_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC---_0LD0LC_1LE1LD_1RF0LE_0LA1RG_0RF0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D G F [0] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_373_14 : ~halts (TM_from_str "1RB0LB_1RC0RG_1RD0RA_1LE1RD_0LF0LE_1RG1RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LG_1LD0LA_1RE1LD_0RF0RE_1LG1LD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_373_15 : ~halts (TM_from_str "1RB0LB_1RC0RG_1RD0RA_1LE1RD_1LF0LE_1RC0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LG_1LD0LA_1RE1LD_1RF0RE_1LC0RE_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_373_16 : ~halts (TM_from_str "1RB0LB_1RC0RG_1RD0RA_1LE1RD_1LF0LE_1RC0LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LG_1LD0LA_1RE1LD_1RF0RE_1LC0RE_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_373_17 : ~halts (TM_from_str "1RB0LC_0LA1LA_1LD0LG_1RE1LD_0LF0RE_0RD1LA_1LC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_373_18 : ~halts (TM_from_str "1RB0LC_0LC1RB_0LA0RD_1LE1RF_1LF---_1LA0RG_1RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LB_0RA0LD_1RE1LF_1RF---_1RA0LG_1LF1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_373_19 : ~halts (TM_from_str "1RB0LC_0LC1RE_0LA1LD_1LA0RE_1RD1RF_0LB1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LE_0RA1RD_1RA0LE_1LD1LF_0RB1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_373_20 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RA_1RG1RE_1LF1RE_0LD0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD0LA_1LG1LE_1RF1LE_0RD0RF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_373_21 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RD_0RC1LE_1LA1LG_1LB0LF_0RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_373_22 : ~halts (TM_from_str "1RB0LD_1RC0RE_0RD1RC_1LE1RA_1LF0RG_1RC0LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_0LD1LC_1RE1LA_1RF0LG_1LC0RF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_373_23 : ~halts (TM_from_str "1RB0LD_1RC1LB_0RD0RC_0LE1LB_1LF1LB_0LA1LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_373_24 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RC_0RF1LE_1LD1LG_---1LB_0RB0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
