(* BEC7_2051.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2051) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2051_00 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0RA_1LE1RG_1LF1RE_0RD0LF_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1LD0LA_1RE1LG_1RF1LE_0LD0RF_1RF0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2051_01 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RA_1LE0RG_1LF1RE_0RD0LF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LA_1RE0LG_1RF1LE_0LD0RF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_2051_02 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF1RC_---1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF1LC_---1LG_0RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2051_03 : ~halts (TM_from_str "1RB1RC_1LA0RE_---1LD_1LF1LB_0LF0RB_1LG0LC_0RD1LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2051_04 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1RG_1LD1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1LG_1RD1LF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2051_05 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RE0LD_1LB---_1RF0RA_1LG1RE_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LE_1LE0RD_1RB---_1LF0LA_1RG1LE_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2051_06 : ~halts (TM_from_str "1RB1RC_1LC1RF_0LE1RD_---1LE_0RA1LB_1LG0RF_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC1LF_0RE1LD_---1RE_0LA1RB_1RG0LF_0RG0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=10 d1=01 *)
Lemma bec7_2051_07 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LA0RD_1RE0RE_1LF1RD_---0LG_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LC_1RA0LD_1LE0LE_1RF1LD_---0RG_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat D G C [1;0] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2051_08 : ~halts (TM_from_str "1RB1RD_0LC---_1LG0RD_1RE0RA_1LF1RC_1LG1RF_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC---_1RG0LD_1LE0LA_1RF1LC_1RG1LF_0LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2051_09 : ~halts (TM_from_str "1RB1RD_0LC0RD_1RA0LD_0RB1LE_1LC0LF_1LA0LG_1LA---") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_2051_10 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0LC_1RE1LC_1RF0RE_0LG0LA_1LA1LG") c0.
Proof. solve_bec7_vm 1000%N 0%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2051_11 : ~halts (TM_from_str "1RB1RD_1LC0LC_0RA0LB_1RE---_1RG0RF_1RG0RD_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RC_0LA0RB_1LE---_1LG0LF_1LG0LD_1RB0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_2051_12 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LD0LC_1RE0RF_1RG1RF_0RD0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LB_1RD0RC_1LE0LF_1LG1LF_0LD0RB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2051_13 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LD0RD_1RE0LD_0RB1RE_---1RG_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LF_1RD0LD_1LE0RD_0LB1LE_---1LG_0RA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_2051_14 : ~halts (TM_from_str "1RB1RD_1RC---_0RD0RC_1RE1RA_1LF1RC_0RA1LG_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_0LD0LC_1LE1LA_1RF1LC_0LA1RG_0RF0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2051_15 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0RB_1LE1RG_0RA0LF_0LE1LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0LB_1RE1LG_0LA0RF_0RE1RD_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_2051_16 : ~halts (TM_from_str "1RB1RD_1RC1LF_0LA0RC_1LE0LD_1LB0LF_1LG1LD_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_2051_17 : ~halts (TM_from_str "1RB1RD_1RC1RC_0RD---_1LE0RA_1LF1RE_0LG0LF_0RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LC_0LD---_1RE0LA_1RF1LE_0RG0RF_0LB1RG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2051_18 : ~halts (TM_from_str "1RB1RD_1RC1RC_0RD---_1LE0RA_1LF1RE_1LG0LF_0RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LC_0LD---_1RE0LA_1RF1LE_1RG0RF_0LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2051_19 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LA1RC_1LE0RD_0LE1LA_0RC1RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_0RA1LC_1RE0LD_0RE1RA_0LC1LG_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2051_20 : ~halts (TM_from_str "1RB1RE_0LC---_0LC0LD_1RA1LD_1RF0RF_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_0RC0RD_1LA1RD_1LF0LF_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2051_21 : ~halts (TM_from_str "1RB1RE_0LC---_0LE1LD_1LE0RG_0RF0LC_1RG0RA_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_0RE1RD_1RE0LG_0LF0RC_1LG0LA_1LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2051_22 : ~halts (TM_from_str "1RB1RE_0LC---_1RD1LC_1RA0RE_0RF1RE_1LG1RF_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_1LD1RC_1LA0LE_0LF1LE_1RG1LF_0RC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_2051_23 : ~halts (TM_from_str "1RB1RE_0LC0RF_1RD1LB_1RA---_1LC1LG_0RB0LE_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2051_24 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LC0LD_1LA0LA_1LE1LF_1LG1LD_0LA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
