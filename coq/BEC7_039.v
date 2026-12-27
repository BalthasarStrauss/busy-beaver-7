(* BEC7_039.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 39) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_039_00 : ~halts (TM_from_str "1RB---_0LB0LC_1RD1RG_0RE0RF_1LC1RE_1RA0LA_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RB0RC_1LD1LG_0LE0LF_1RC1LE_1LA0RA_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_039_01 : ~halts (TM_from_str "1RB---_0LC0RA_1LE0LD_1LC1LB_1RF1LE_0LG0RF_0RE1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_039_02 : ~halts (TM_from_str "1RB---_0LC1LB_1LF0RD_1LE1RD_1LA0LB_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_039_03 : ~halts (TM_from_str "1RB---_0LC1LD_1LA1RD_0LB1LE_1RF0LE_0RF0RG_1RD1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_039_04 : ~halts (TM_from_str "1RB---_0LC1RC_0LF1LD_1LE1RD_1LA0LE_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_039_05 : ~halts (TM_from_str "1RB---_0RC0LA_0LD0RG_1LE0LB_1LF0LC_1RC1LE_1RF0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_039_06 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RA_1LE0LD_1RG1LF_1LD1RF_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_1RD1LA_1RE0RD_1LG1RF_1RD1LF_1RB1LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat F D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_039_07 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0LC_1LE0LF_1LC1RE_0RA1RG_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_0LD0RC_1RE0RF_1RC1LE_0LA1LG_1RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_039_08 : ~halts (TM_from_str "1RB---_0RC1LB_1LD1RC_0LE0LD_1RF0RC_0RG0RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RB_1RD1LC_0RE0RD_1LF0LC_0LG0LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_039_09 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RB_0LB0LE_0LF1LA_1RG1LF_0RB0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_039_10 : ~halts (TM_from_str "1RB---_0RC1RF_0LD0RD_1LE0RG_1RB0LE_1RB1RC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_0RD0LD_1RE0LG_1LB0RE_1LB1LC_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_039_11 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RA_1LE0LD_0RB1RF_1LD1RF_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LA_1RE0RD_0LB1LF_1RD1LF_1LE0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_039_12 : ~halts (TM_from_str "1RB---_1LC0LD_0RD1LB_1RE1LD_0LA0LF_1RG1LF_0RE0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_039_13 : ~halts (TM_from_str "1RB---_1LC0RB_0LC0LD_1RE0RF_1RD1RA_1LG1RF_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC0RD_1LE0LF_1LD1LA_1RG1LF_0RD0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_039_14 : ~halts (TM_from_str "1RB---_1LC0RB_0LC1LD_0RE1LF_0RG1RD_0RC1LA_0LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0RC1RD_0LE1RF_0LG1LD_0LC1RA_0RA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_039_15 : ~halts (TM_from_str "1RB---_1LC0RB_0LD1LC_1RA1LE_0LC1LF_1LC0LG_---0LE") c0.
Proof. solve_bec7_vm 1000%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_039_16 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_0LC0RA_1LB1RF_1LE1RC_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LE0RD_0RC0LA_1RB1LF_1RE1LC_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_039_17 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LC1LB_0LF0RE_0LC1RA_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_0RC1RB_0RF0LE_0RC1LA_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_039_18 : ~halts (TM_from_str "1RB---_1LC1LD_1RE1LA_1LB0LD_1RF1LE_1RG0RF_1LC0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_039_19 : ~halts (TM_from_str "1RB---_1LC1LG_0RE1LD_1LE0RD_0LF1RD_1RC1LA_1LB0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_039_20 : ~halts (TM_from_str "1RB---_1LC1RA_0LC1LD_1RE0RF_0RA0RF_0LD0RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RC1RD_1LE0LF_0LA0LF_0RD0LG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_039_21 : ~halts (TM_from_str "1RB---_1LC1RA_1LD1LD_0RD1RE_0RA0RF_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1RD1RD_0LD1LE_0LA0LF_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_039_22 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0RB_0RF0RG_1LF0RG_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE0LB_0LF0LG_1RF0LG_1LA1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_039_23 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0RG_0RF1LF_1LD1RF_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE0LG_0LF1RF_1RD1LF_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_039_24 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_---0RF_1RA0RG_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_---0LF_1LA0LG_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
