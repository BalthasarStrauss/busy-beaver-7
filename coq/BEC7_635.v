(* BEC7_635.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 635) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_635_00 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RG_1LE0RG_0RF0LE_0LG---_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LG_1RE0LG_0LF0RE_0RG---_1LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_635_01 : ~halts (TM_from_str "1RB0RD_0RC1RC_1LD0LF_1LE0RE_1RB0LE_0RG1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LC_1RD0RF_1RE0LE_1LB0RE_0LG1LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_635_02 : ~halts (TM_from_str "1RB0RD_0RC1RD_0RD---_1RE0RA_1LF1LE_1RB1LG_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LD_0LD---_1LE0LA_1RF1RE_1LB1RG_0RG0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_635_03 : ~halts (TM_from_str "1RB0RD_1LC---_1LG1RA_1RE1RD_1LF0RE_0LF0LG_1RC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC---_1RG1LA_1LE1LD_1RF0LE_0RF0RG_1LC1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=01 *)
Lemma bec7_635_04 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RA1LB_0LE0RA_1LE0LF_1LB1RD_---1LC") c0.
Proof. solve_bec7_vm 1000%N 4%nat B D B [1;0] [1;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_635_05 : ~halts (TM_from_str "1RB0RD_1LC1RA_0RD0LC_1LB1RE_1RA1RF_0LF1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_0LD0RC_1RB1LE_1LA1LF_0RF1LG_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_635_06 : ~halts (TM_from_str "1RB0RD_1RC---_0RD0RA_1RE0LB_1LF1RE_0LG0LF_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC---_0LD0LA_1LE0RB_1RF1LE_0RG0RF_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_635_07 : ~halts (TM_from_str "1RB0RD_1RC0RA_1RD---_1LE1RF_0LG0LF_0RD1RD_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LA_1LD---_1RE1LF_0RG0RF_0LD1LD_1LA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_635_08 : ~halts (TM_from_str "1RB0RD_1RC0RD_1LA0RG_1LF1RE_1RD---_0LA0LF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LD_1RA0LG_1RF1LE_1LD---_0RA0RF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_635_09 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_0LE1LG_1LF1LA_---0LG_1RD0LE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_635_10 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE0LD_1LF0LG_1LB1RE_---1LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_635_11 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD1RG_0RB1LE_0RF0LE_0LC0RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD1LG_0LB1RE_0LF0RE_0RC0LC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [1;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_635_12 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LA0LC_1LC1RD_0RF0RG_0LA1RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LE_1RA0RC_1RC1LD_0LF0LG_0RA1LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_635_13 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LA0RG_1LF1RE_1RD---_0LA0LF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LF_1RA0LG_1RF1LE_1LD---_0RA0RF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_635_14 : ~halts (TM_from_str "1RB0RE_1LC---_0RD0LC_1LB1RA_1RG0RF_1RA1RE_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_0LD0RC_1RB1LA_1LG0LF_1LA1LE_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=001 *)
Lemma bec7_635_15 : ~halts (TM_from_str "1RB0RE_1LC0RC_---1LD_1LE1LD_1LF0RG_1RA0LD_0RA1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat D G A [0] [0] [0;0;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=001 *)
Lemma bec7_635_16 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD0LB_1RA1LG_1RA0RE_0LC0LB_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_635_17 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LD1LB_1RA0LC_0RA0RF_---1RD_0LA1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat C E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_635_18 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LB1LA_0RC0RF_1LG0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RC_1RB1RA_0LC0LF_1RG0LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_635_19 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RE0LD_1RA0LC_0RF1LG_1LA1RE_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LE0RD_1LA0RC_0LF1RG_1RA1LE_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_635_20 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LA0LD_1LB0LC_0LF0RF_1LG---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RA0RD_1RB0RC_0RF0LF_1RG---_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D C [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_635_21 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RE0LG_1RA1RF_0RA---_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LE0RG_1LA1LF_0LA---_1RD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_635_22 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RE0LD_1LB0LC_0LF0RA_1RC---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1LE0RD_1RB0RC_0RF0LA_1LC---_1LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_635_23 : ~halts (TM_from_str "1RB0RE_1RC0LB_0RD---_1RE0RD_1LF0RB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0RB_0LD---_1LE0LD_1RF0LB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_635_24 : ~halts (TM_from_str "1RB0RE_1RC0RE_1RD0RG_1LA---_1LF1RE_0LA0LF_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LE_1LD0LG_1RA---_1RF1LE_0RA0RF_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
