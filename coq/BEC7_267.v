(* BEC7_267.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 267) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_267_00 : ~halts (TM_from_str "1RB---_1LC1RA_0LC1LD_0RE1RE_0RA1LF_1RD0RG_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RC1RD_0LE1LE_0LA1RF_1LD0LG_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_267_01 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_0RE1LF_1LD1RE_1RF1RG_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_0LE1RF_1RD1LE_1LF1LG_0LE0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_267_02 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE0RA_1RE0RF_1LG1RF_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE0LA_1LE0LF_1RG1LF_0LC0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_267_03 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE1LC_0RF1LE_1RG0RG_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE1RC_0LF1RE_1LG0LG_1LB1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_267_04 : ~halts (TM_from_str "1RB---_1LC1RA_0RA1LD_1RE1RF_---1RC_1LG0RF_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0LA1RD_1LE1LF_---1LC_1RG0LF_0RG0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_267_05 : ~halts (TM_from_str "1RB---_1LC1RA_1RG1RD_1LE0RD_0LE0LF_0RB0LC_1RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1LG1LD_1RE0LD_0RE0RF_0LB0RC_1LF0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_267_06 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_0LB1RE_1LF0RF_1RA0RG_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_0RB1LE_1RF0LF_1LA0LG_1LF1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_267_07 : ~halts (TM_from_str "1RB---_1LC1RD_0LF1RD_0RB0RE_0RB0RA_1LG0LC_0RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_0RF1LD_0LB0LE_0LB0LA_1RG0RC_0LE0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F C [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_267_08 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RG_1LE1RD_1LF0LE_0RC1RG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LG_1RE1LD_1RF0RE_0LC1LG_0LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_267_09 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RC_0LD0LE_1LG1LF_1LE1LA_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LC_0RD0RE_1RG1RF_1RE1RA_0LF1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_267_10 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB0LE_1RF0RB_1LG0LF_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_267_11 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF1RE_1LA0LG_1LF1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_267_12 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE1RD_1RD0LF_0LG1LF_1RF1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_267_13 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RE_1LA---_1RF1RE_1LG0RF_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_0LD0LE_1RA---_1LF1LE_1RG0LF_0RG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_267_14 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_1LE0LG_0LG0LF_0RD1LF_1LA1RC") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_267_15 : ~halts (TM_from_str "1RB---_1RC1LD_1RD0LG_1LE0RF_1LA1LB_0RD1RC_1LC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_267_16 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0LD_0RB0LC_0RF1RG_0LC1RA_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RE_1RD0RD_0LB0RC_0LF1LG_0RC1LA_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_267_17 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RC_0LE0LD_0RF1RB_1RG0RG_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1RD1LC_0RE0RD_0LF1LB_1LG0LG_0LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_267_18 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RG_1RF0LE_0LD1LC_0RA1RB_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1RD0LG_1LF0RE_0RD1RC_0LA1LB_1LC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_267_19 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1RB0LE_0LD1LC_0LG1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1LB0RE_0RD1RC_0RG1LA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_267_20 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1RB0LE_0LD1LC_1RC0LG_1RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1LB0RE_0RD1RC_1LC0RG_1LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_267_21 : ~halts (TM_from_str "1RB---_1RC1RG_0RD1RB_1LE1RC_0LF1LE_0RA0LE_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_0LD1LB_1RE1LC_0RF1RE_0LA0RE_1LC0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F E [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_267_22 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0RA_1RE0RG_1LF1RB_1LB0LF_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1LD0LA_1LE0LG_1RF1LB_1RB0RF_0LC0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_267_23 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LA1LD_1LA1RG_0RF0RC_1RD---_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_1RA1RD_1RA1LG_0LF0LC_1LD---_1LD0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_267_24 : ~halts (TM_from_str "1RB0LA_0RC1LD_1LD1RE_1LA1RD_0RF0RE_0RG1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RD_1RD1LE_1RA1LD_0LF0LE_0LG1LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A [1] [0] [1] [1] 5000%N. Qed.
