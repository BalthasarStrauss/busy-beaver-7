(* BEC7_1285.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1285) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1285_00 : ~halts (TM_from_str "1RB0RF_0LB1RC_0RD---_1LE1RD_1RE1LA_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RB1LC_0LD---_1RE1LD_1LE1RA_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1285_01 : ~halts (TM_from_str "1RB0RF_0LC0LB_1RE0RD_1LB1RD_1RA1LF_1LC1RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RB_1LE0LD_1RB1LD_1LA1RF_1RC1LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1285_02 : ~halts (TM_from_str "1RB0RF_0LC0RF_1LE1LD_1LE1LG_1RA0LC_0RB1RA_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat C F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1285_03 : ~halts (TM_from_str "1RB0RF_0LC1LG_1RC0RD_1RE1RD_1LF0RE_0LF0LB_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC1RG_1LC0LD_1LE1LD_1RF0LE_0RF0RB_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1285_04 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA1RC_1LD1LE_---1RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA1LC_1RD1RE_---1LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1285_05 : ~halts (TM_from_str "1RB0RF_1LC---_1LD1RC_1LE0LD_0RF1LC_1RA0RG_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RD1LC_1RE0RD_0LF1RC_1LA0LG_1RF0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1285_06 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC0LD_1RD0RE_1LA1LE_---1RG_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC0RD_1LD0LE_1RA1RE_---1LG_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1285_07 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD1LB_1LE1RD_0RA0LE_---1RG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD1RB_1RE1LD_0LA0RE_---1LG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1285_08 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE0RB_1LF1LG_1RD0RB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE0LB_1RF1RG_1LD0LB_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1285_09 : ~halts (TM_from_str "1RB0RF_1LC1RB_0RD0LC_1LB1RE_1RG0RA_1RE1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0LD0RC_1RB1LE_1LG0LA_1LE1LA_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1285_10 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LC_0RD0RE_1LF0LA_1RA0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RC_0LD0LE_1RF0RA_1LA0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1285_11 : ~halts (TM_from_str "1RB0RF_1RC---_1RD1LD_1LE0RE_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1LD1RD_1RE0LE_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1285_12 : ~halts (TM_from_str "1RB0RF_1RC---_1RD1LD_1RE0RE_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1LD1RD_1LE0LE_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1285_13 : ~halts (TM_from_str "1RB0RF_1RC0RF_1RD0RE_0LC---_1LA1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LF_1LD0LE_0RC---_1RA1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1285_14 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD1RF_1LE1RD_1LA0LE_0RA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LF_1RD1LF_1RE1LD_1RA0RE_0LA0RG_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1285_15 : ~halts (TM_from_str "1RB0RG_1LC---_0RD1RC_1LE0RA_1LF1RB_0LB0LF_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_0LD1LC_1RE0LA_1RF1LB_0RB0RF_0RF0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1285_16 : ~halts (TM_from_str "1RB0RG_1LC0LB_0LA1LD_1RE---_1LA0RF_1RF1RE_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RB_0RA1RD_1LE---_1RA0LF_1LF1LE_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1285_17 : ~halts (TM_from_str "1RB0RG_1LC0LD_0RD0LC_1LB1RE_1RA1RF_0RA1RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RD_0LD0RC_1RB1LE_1LA1LF_0LA1LF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1285_18 : ~halts (TM_from_str "1RB0RG_1LC0LG_0RD0LC_1LB1RE_1RA1RF_0RA1LD_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RG_0LD0RC_1RB1LE_1LA1LF_0LA1RD_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1285_19 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RE0LD_0LC0RG_1LB1RF_1RC0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_0LE0RD_0RC0LG_1RB1LF_1LC0RE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1285_20 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RE0LD_0LC1LB_1RB1RF_1LF1RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LA_1LE0RD_0RC1RB_1LB1LF_1RF1LC_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1285_21 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_1LE0RE_1LB1RF_---0RA_1RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_1RE0LE_1RB1LF_---0LA_1LA0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1285_22 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LC_1LE0RF_1LB0RA_---1RE_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RC_1RE0LF_1RB0LA_---1LE_1RD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1285_23 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_1RE0LF_1RF---_0RA0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_1LE0RF_1LF---_0LA0LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_1285_24 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_1LE1RF_0LB0RE_1RA---_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_1RE1LF_0RB0LE_1LA---_0LE1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
