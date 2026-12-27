(* BEC7_1498.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1498) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_1498_00 : ~halts (TM_from_str "1RB0RC_1RC1LA_1LD1RB_0RE0LD_1LC1RF_1RA0RG_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1RA_1RD1LB_0LE0RD_1RC1LF_1LA0LG_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1498_01 : ~halts (TM_from_str "1RB0RC_1RC1LG_1LD0RA_0RD0LE_0LF1LC_1LB---_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1498_02 : ~halts (TM_from_str "1RB0RD_0RC---_1RD0LA_1LE1RA_1LC1RF_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1LD0RA_1RE1LA_1RC1LF_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1498_03 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RF_1LE0RG_1RB0LE_0RE1RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LF_1RE0LG_1LB0RE_0LE1LA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1498_04 : ~halts (TM_from_str "1RB0RD_1LC---_1RE0RA_1RE0LD_0RF1RE_1LG1RG_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_1LE0LA_1LE0RD_0LF1LE_1RG1LG_1RD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_1498_05 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RE0LD_0LC1LB_1RF0RB_0RA0RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1LE0RD_0RC1RB_1LF0LB_0LA0LG_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1498_06 : ~halts (TM_from_str "1RB0RD_1RC0LD_1LD---_0RE1RD_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RD_1RD---_0LE1LD_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1498_07 : ~halts (TM_from_str "1RB0RD_1RC0RA_1RD0RA_1LE1RC_0RF0LE_0LD1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_1LD0LA_1RE1LC_0LF0RE_0RD1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=11 *)
Lemma bec7_1498_08 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD0RC_1RF1LE_0LE1LA_0RG0RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LF_1RD0LC_1LF1RE_0RE1RA_0LG0LB_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E A [0;1] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0001 *)
Lemma bec7_1498_09 : ~halts (TM_from_str "1RB0RD_1RC1RG_1RD0LE_1LC0RA_1LF0LE_1RA1LE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LG_1LD0RE_1RC0LA_1RF0RE_1LA1RE_---0RA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A E (@nil Sym) (@nil Sym) [0;0;1;1] [0;0;0;1] [0;1;1;1] [0;0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_1498_10 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LF1RD_1LE---_0RB1LB_0LG0RE_1RE1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat C A A (@nil Sym) (@nil Sym) [0;0;1] [1;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1498_11 : ~halts (TM_from_str "1RB0RE_0LC1LA_1LD1RC_0RB0LD_1RG1RF_0RG---_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1RA_1RD1LC_0LB0RD_1LG1LF_0LG---_1LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=01 *)
Lemma bec7_1498_12 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0RA_0RA0LG_1RF0LD_1LD1RE_1LF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1RD0LA_0LA0RG_1LF0RD_1RD1LE_1RF1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G D [0;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1498_13 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RD_1LE1RG_1RF0LE_0RC1RF_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1RD1LD_1RE1LG_1LF0RE_0LC1LF_1RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1498_14 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RA_1LB1RD_1RG0RF_1RC1RE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LA_1RB1LD_1LG0LF_1LC1LE_1LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat D B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1498_15 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA1RG_1RC---_1LF1RE_0LA0LF_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_1RA1LG_1LC---_1RF1LE_0RA0RF_1RA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1498_16 : ~halts (TM_from_str "1RB0RE_1LC---_0RD0LC_1LB1RA_1RG0RF_1LC1RE_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0LD0RC_1RB1LA_1LG0LF_1RC1LE_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1498_17 : ~halts (TM_from_str "1RB0RE_1LC1LF_1RA0LD_1LC1LB_1RF1RC_1LD1LG_---0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1498_18 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1RE0LC_1RA0RF_0RG---_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1LE0RC_1LA0LF_0LG---_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1498_19 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RD0RF_1RG1RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LD0LF_1LG1LE_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1498_20 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RE1LG_1RA1RF_0RA---_1RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LE1RG_1LA1LF_0LA---_1LD0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1498_21 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RD0LC_0LE1RG_1RA1LF_0RD0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1LD0RC_0RE1LG_1LA1RF_0LD0RC_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1498_22 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LE0LD_0RB1RD_1RD0LE_---1RG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_1RE0RD_0LB1LD_1LD0RE_---1LG_1RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=1100 *)
Lemma bec7_1498_23 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD1LC_1RE0LC_0LF0RF_1RA1RD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD1RC_1LE0RC_0RF0LF_1LA1LD_---0LD")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat E D (@nil Sym) (@nil Sym) [1;1;1;0] [1;1;0;0] [1;1;1;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1498_24 : ~halts (TM_from_str "1RB0RF_0LC0LC_0RD0LC_1LE1RA_1LC1RE_1RD0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0RC_0LD0RC_1RE1LA_1RC1LE_1LD0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
