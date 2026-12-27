(* BEC7_1963.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1963) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1963_00 : ~halts (TM_from_str "1RB0LA_1LC---_0RE1LD_0RE0LG_1RF1RE_1LG0RC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_0LE1RD_0LE0RG_1LF1LE_1RG0LC_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1963_01 : ~halts (TM_from_str "1RB0LA_1LC---_1RE0LD_1LC0LB_1RF1LE_1RG0RF_0LA0RF") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1963_02 : ~halts (TM_from_str "1RB0LA_1LC0RB_1LD1LA_1RE1LE_1RG0RF_---1RD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LB_1RD1RA_1LE1RE_1LG0LF_---1LD_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1963_03 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RA1LD_0LC0RG_0RF1RC_---1RE_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_0LA1RD_0RC0LG_0LF1LC_---1LE_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1963_04 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LD1RD_0RB0LC_0RF1RG_---1LG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_1RD1LD_0LB0RC_0LF1LG_---1RG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1963_05 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RC_1LA0LD_1RE1LF_1RC1RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LE_1RD1LC_1RA0RD_1LE1RF_1LC1LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1963_06 : ~halts (TM_from_str "1RB0LB_0RC1RA_0RD0RE_1RE0RA_1LF1RG_---1LG_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LA_0LD0LE_1LE0LA_1RF1LG_---1RG_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat D G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_1963_07 : ~halts (TM_from_str "1RB0LB_0RC1RA_0RD0RE_1RE0RD_1LF1RG_---1LG_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LA_0LD0LE_1LE0LD_1RF1LG_---1RG_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat D G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1963_08 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LD1RC_0LE0LD_0RF0RA_1RG---_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LE_1RD1LC_0RE0RD_0LF0LA_1LG---_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1963_09 : ~halts (TM_from_str "1RB0LB_1LC1RG_0LD1LB_1RE0LD_0RE0RF_0LA1RE_---1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1963_10 : ~halts (TM_from_str "1RB0LB_1RC0RE_1RD0RC_1LB1RG_1LF1RE_0LA0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LE_1LD0LC_1RB1LG_1RF1LE_0RA0RF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1963_11 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LD0RB_0LE0RG_1LF---_1LA0LG_0RD0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1963_12 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LD1RB_0LE0RG_1LF---_1LA0LG_0RD1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1963_13 : ~halts (TM_from_str "1RB0LC_0LA1RG_1LD1LC_1RE0RA_---1RF_1LG0RF_0RD1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1963_14 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD1RD_1LE0RF_1RA0LE_0RD1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD1LD_1RE0LF_1LA0RE_0LD1LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1963_15 : ~halts (TM_from_str "1RB0LC_1RC0RA_1RD1LE_1RE---_1LF0RG_1LG1RF_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LA_1LD1RE_1LE---_1RF0LG_1RG1LF_1RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1963_16 : ~halts (TM_from_str "1RB0LC_1RC0RC_0LD1RC_1RG0RE_1LF1RE_1LD0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LC_0RD1LC_1LG0LE_1RF1LE_1RD0RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=11 *)
Lemma bec7_1963_17 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RE1LD_1LC0LD_1RB1RE_0RA0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LE1RD_1RC0RD_1LB1LE_0LA0LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1963_18 : ~halts (TM_from_str "1RB0LD_1LC1RC_1LC1RA_0LA1LE_1LA0RF_1RE1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LC_1RC1LA_0RA1RE_1RA0LF_1LE1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D A [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1963_19 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RE_0LA1LC_1RC1RF_1RC1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LE_0RA1RC_1LC1LF_1LC1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1963_20 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RF_0LG1LC_1RF1RE_1RC1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LF_0RG1RC_1LF1LE_1LC1LB_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1963_21 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD---_1LE0RD_0LB1LE_1LG0RB_1RE0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat E D D [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1963_22 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RG_0LA0RE_1LF0LB_1LC---_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LG_0RA0LE_1RF0RB_1RC---_1LC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1963_23 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_1LF1LC_1RC1RA_---1RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LB_1RF1RC_1LC1LA_---1LG_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1963_24 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RB_0LG1LE_1LA0RB_1RE1RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LB_0RG1RE_1RA0LB_1LE1LA_---0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
