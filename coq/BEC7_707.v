(* BEC7_707.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 707) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_707_00 : ~halts (TM_from_str "1RB0RC_1LC---_0RG0RD_1LE1RD_0LF0LE_1LC0RD_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_0LG0LD_1RE1LD_0RF0RE_1RC0LD_1LA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_707_01 : ~halts (TM_from_str "1RB0RC_1RC0RE_0RD---_1RE1RD_1LF0RD_1RA0LG_0LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0LE_0LD---_1LE1LD_1RF0LD_1LA0RG_0RF1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_707_02 : ~halts (TM_from_str "1RB0RC_1RC1LB_1RD0RC_1LE1LB_0LA0LF_1LG1LA_0LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_707_03 : ~halts (TM_from_str "1RB0RD_0RC1RD_0RD---_1LE0RB_1LF1RE_0RG0LF_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LD_0LD---_1RE0LB_1RF1LE_0LG0RF_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_707_04 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RA1LB_0LE0RA_1LE0LF_1LB0LF_---1LC") c0.
Proof. solve_bec7_vm 500%N 4%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_707_05 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LA0RC_1RF0LE_1LD0LD_0RG1LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LA_1RA0LC_1LF0RE_1RD0RD_0LG1RC_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_707_06 : ~halts (TM_from_str "1RB0RE_0LB0LC_1RD1LC_1RE1RA_1RF1RE_0RG---_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB0RC_1LD1RC_1LE1LA_1LF1LE_0LG---_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=01 d1=1 *)
Lemma bec7_707_07 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LE0LD_1LC---_0LF0LC_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G A [0;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_707_08 : ~halts (TM_from_str "1RB0RE_0LC1RE_1LD1RC_0RB0LD_0RF1RF_1RC1RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC1LE_1RD1LC_0LB0RD_0LF1LF_1LC1LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_707_09 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LA1RC_1RC1RG_1LF1RE_0LA0LF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RA1LC_1LC1LG_1RF1LE_0RA0RF_0RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_707_10 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LA1RC_1RE1RG_1LF1RE_0LA0LF_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RA1LC_1LE1LG_1RF1LE_0RA0RF_---1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_707_11 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA1RC_0LA1RG_1LF1RE_0LA0LF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_1RA1LC_0RA1LG_1RF1LE_0RA0RF_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_707_12 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RD0LC_1LB1RD_1LA1RF_1RG---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_0LD0RC_1RB1LD_1RA1LF_1LG---_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_707_13 : ~halts (TM_from_str "1RB0RE_1LC1LG_0LE0LD_1LB---_1RF0LE_0RF0RA_0LB0LD") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_707_14 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LB1RD_1RB0RF_1LE0RG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RC_1RB1LD_1LB0LF_1RE0LG_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=01 *)
Lemma bec7_707_15 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RF0LD_1LE0LD_1RA1LC_0RB1RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LF0RD_1RE0RD_1LA1RC_0LB1LG_---1LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A D E [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_707_16 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LD0LC_0RE0LB_1RF1LF_0RA0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0RD0RC_0LE0RB_1LF1RF_0LA0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_707_17 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RD0RF_0RG1RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LD0LF_0LG1LE_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_707_18 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LC1LA_0RF1LE_1LC0RE_1RG---_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LD_0RC1RA_0LF1RE_1RC0LE_1LG---_1RC1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_707_19 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LF0LD_1RA0LF_0RB1RE_0RG0LD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RF0RD_1LA0RF_0LB1LE_0LG0RD_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=0001 *)
Lemma bec7_707_20 : ~halts (TM_from_str "1RB0RE_1LC1RG_0RD0LC_1LB0LE_1RF1RF_1RA0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_0LD0RC_1RB0RE_1LF1LF_1LA0RA_0LB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_707_21 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0LG_1LA1RD_1LF1RE_0LA0LF_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1RD0RG_1RA1LD_1RF1LE_0RA0RF_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_707_22 : ~halts (TM_from_str "1RB0RE_1RC---_1RD1LC_1LC1RA_1RF1RE_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_1LD1RC_1RC1LA_1LF1LE_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_707_23 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD1RC_1RE0LD_1LF0RG_---1LD_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD1LC_1LE0RD_1RF0LG_---1RD_1RG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_707_24 : ~halts (TM_from_str "1RB0RE_1RC1RD_1RD0RB_1LA0RG_1LF1RE_0LA0LF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LD_1LD0LB_1RA0LG_1RF1LE_0RA0RF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
