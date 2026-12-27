(* BEC7_2062.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2062) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0011 *)
Lemma bec7_2062_00 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LF1LD_1RC0LE_1LC0LD_1LA1LG_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B A A (@nil Sym) (@nil Sym) [0;0;1;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2062_01 : ~halts (TM_from_str "1RB0RA_1LC1RB_0LF1LD_0LE0LG_1RC---_1RA1LF_0RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2062_02 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LF1LD_0LE0LA_1LB0LG_1RA1LF_0RD---") c0.
Proof. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=3 qL=- d1=110 *)
Lemma bec7_2062_03 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LF0LD_1LE---_0LC0RB_1RE0LB_1LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1LG_1RF0RD_1RE---_0RC0LB_1LE0RB_1RB1RA")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 3%nat B C (@nil Sym) (@nil Sym) [0;1;0] [1;1;0] [1;0;0] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2062_04 : ~halts (TM_from_str "1RB0RA_1RC0LD_0LB0RF_1LE1LD_1RF0LG_---1RA_1LB0RC") c0.
Proof. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2062_05 : ~halts (TM_from_str "1RB0RA_1RC0RG_1RD0RG_1LE1LB_1LF1RE_0RD0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LG_1LD0LG_1RE1RB_1RF1LE_0LD0RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2062_06 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD0RA_---0LE_0LG0LF_1RC1RF_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2062_07 : ~halts (TM_from_str "1RB0RA_1RC1RC_1LD0RA_1LG0LE_1LG1LF_0LG---_1RC1LD") c0.
Proof. solve_bec7_vm 1000%N 3%nat D A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=0010 *)
Lemma bec7_2062_08 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LB0RA_---0LE_0LG0LF_1LG1RF_1LC0LE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat G A (@nil Sym) (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;0;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2062_09 : ~halts (TM_from_str "1RB0RB_0RC1RE_1LD0RB_1LE1LF_1RA0LD_1LE1LG_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2062_10 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD0LC_1RE0RF_0RD0RA_1LB0RG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD0RC_1LE0LF_0LD0LA_1RB0LG_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2062_11 : ~halts (TM_from_str "1RB0RB_1RC0RG_1RD0RG_1LE1RD_0RF0LE_1LD1RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC0LG_1LD0LG_1RE1LD_0LF0RE_1RD1LA_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2062_12 : ~halts (TM_from_str "1RB0RC_0LA1RG_0LD1LF_1RE0LC_1RF1RB_1LD0RE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1LG_0RD1RF_1LE0RC_1LF1LB_1RD0LE_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_2062_13 : ~halts (TM_from_str "1RB0RC_0LC1RE_---0LD_1LA1LD_1LC0RF_0RG0RE_1RB0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_2062_14 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RD1LC_---0RE_1LF0LE_1RG1LE_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2062_15 : ~halts (TM_from_str "1RB0RC_0RC---_1RD1RC_1LE0RD_0LE0LF_1RG1LF_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC---_1LD1LC_1RE0LD_0RE0RF_1LG1RF_1RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_2062_16 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1RC_1LA0LD_0RF1LF_0LG1RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1LC_1RA0RD_0LF1RF_0RG1LF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2062_17 : ~halts (TM_from_str "1RB0RC_1LC---_1RD0LC_0RE1RD_1LB1RF_0RB1RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC---_1LD0RC_0LE1LD_1RB1LF_0LB1LG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2062_18 : ~halts (TM_from_str "1RB0RC_1RC0RB_1LD1LA_0RG0LE_0LD1RF_1RG---_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0LB_1RD1RA_0LG0RE_0RD1LF_1LG---_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_2062_19 : ~halts (TM_from_str "1RB0RC_1RC1LF_0LD0RA_0LF1LE_0LD1LE_1LB0RG_---0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat F A B [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2062_20 : ~halts (TM_from_str "1RB0RC_1RC1LG_1LD0RA_0LF0LE_0LG1LC_0RA---_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2062_21 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD0RF_0LD1LE_1RE1RA_0RC1LB_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LG_1RD0LF_0RD1RE_1LE1LA_0LC1RB_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_2062_22 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD1RG_1LE0RF_0LE0LF_1RB0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0LB_1RD1LG_1RE0LF_0RE0RF_1LB0RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E F [1] [0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2062_23 : ~halts (TM_from_str "1RB0RD_1LC1RB_1RD0LC_0LE0RF_1LA1LC_1RG---_0RE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LB_1LD0RC_0RE0LF_1RA1RC_1LG---_0LE1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=11 *)
Lemma bec7_2062_24 : ~halts (TM_from_str "1RB0RD_1LC1RD_1LE1RA_0RB1RA_0LF1LG_0RD0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LD_1RE1LA_0LB1LA_0RF1RG_0LD0RE_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E F [0] [0] [1;1] [0;1] 5000%N. Qed.
