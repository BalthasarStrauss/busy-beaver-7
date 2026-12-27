(* BEC7_1360.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1360) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=001 *)
Lemma bec7_1360_00 : ~halts (TM_from_str "1RB0RA_1RC0LA_1LD1RA_---0LE_1LB0LF_1LG0LD_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0RA_1RD1LA_---0RE_1RB0RF_1RG0RD_1RB1RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat A F D [1] [0] [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1360_01 : ~halts (TM_from_str "1RB0RA_1RC0LC_0LD0RG_0RF1LE_1RG1LF_0LB---_1RA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1360_02 : ~halts (TM_from_str "1RB0RB_1LA1RC_1LD0RC_0LE1LD_0RF0LG_1LA---_0LF1LA") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1360_03 : ~halts (TM_from_str "1RB0RB_1LC0LA_1LE0LD_1LB---_1RF0LC_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1360_04 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LC0LD_1LE0LC_1RF0RG_1LB0RE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RC0RD_1RE0RC_1LF0LG_1RB0LE_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1360_05 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_1RE1LC_0RG0RF_1RE0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_1LE1RC_0LG0LF_1LE0LA_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1360_06 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD---_1LE1RG_1LF1RE_0RD0LF_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1LA_1LD---_1RE1LG_1RF1LE_0LD0RF_1RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1360_07 : ~halts (TM_from_str "1RB0RC_0LA0RB_1LD1LF_0LE1LA_1RA1LC_0RE0LG_---0LC") c0.
Proof. solve_bec7_vm 1000%N 4%nat D B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=10 d1=11 *)
Lemma bec7_1360_08 : ~halts (TM_from_str "1RB0RC_0LA1RF_0LD1RG_1LE0LE_1LA0LD_0RF0RA_---0RB") c0.
Proof. solve_bec7_vm 1000%N 4%nat E F B [1;0] [1;0] [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1360_09 : ~halts (TM_from_str "1RB0RC_0LC---_1RE0RD_1LE1RC_1LF1RA_1LG1RF_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RC---_1LE0LD_1RE1LC_1RF1LA_1RG1LF_0LE0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1360_10 : ~halts (TM_from_str "1RB0RC_0RC1RG_1RD1RC_1LE0RD_0LE0LF_1RA1LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0LC1LG_1LD1LC_1RE0LD_0RE0RF_1LA1RF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1360_11 : ~halts (TM_from_str "1RB0RC_1LA1LE_0RD0RC_1LB1LG_1RD0LF_0LE---_1RC1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1360_12 : ~halts (TM_from_str "1RB0RC_1LC1LF_0RA1RD_1RA0LE_1LD1LE_1LG1LF_---1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1360_13 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RE0LD_1LB0LD_0LB0RF_1RA1RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LA_0LE0RD_1RB0RD_0RB0LF_1LA1LG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1360_14 : ~halts (TM_from_str "1RB0RC_1RC---_0LD0RA_1LC0LE_0LF1LE_1RG0RD_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E A C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1360_15 : ~halts (TM_from_str "1RB0RC_1RC---_1RD0LG_1LE0RF_1RE0LF_0RD0LA_1LC1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=001 *)
Lemma bec7_1360_16 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_0LG0LE_0RC1LF_1LE1LD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC0RD_1RB1LA_0RG0RE_0LC1RF_1RE1RD_1LE---")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat A E (@nil Sym) (@nil Sym) [0;1;1] [0;0;1] [1;1;1] [0;0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1360_17 : ~halts (TM_from_str "1RB0RC_1RC1LA_1LD0RB_0RG0LE_0LD1RF_1RG---_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1RA_1RD0LB_0LG0RE_0RD1LF_1LG---_1RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1360_18 : ~halts (TM_from_str "1RB0RC_1RC1LG_1LD0RA_---0LE_0LG0LF_1RC1RF_1LB0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1360_19 : ~halts (TM_from_str "1RB0RC_1RC1RA_1RD0RF_0RE---_1LF0RE_0LF0LG_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1LA_1LD0LF_0LE---_1RF0LE_0RF0RG_1LB1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1360_20 : ~halts (TM_from_str "1RB0RD_0RC0LD_0RD---_0RE1RD_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC0RD_0LD---_0LE1LD_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_1360_21 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RD1LB_1RB0LE_1LF0RD_1LD1LF_---1RA") c0.
Proof. solve_becpos7_vm 1000%N 0%nat F G (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1360_22 : ~halts (TM_from_str "1RB0RD_1LC1RA_0LE0LD_0RB0LF_1RD---_1LG0LD_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_0RE0RD_0LB0RF_1LD---_1RG0RD_1RB1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1360_23 : ~halts (TM_from_str "1RB0RD_1LC1RA_1RD1RC_1LE0RC_1RG0LF_0LE1LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_1LD1LC_1RE0LC_1LG0RF_0RE1RD_---0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1360_24 : ~halts (TM_from_str "1RB0RD_1RC0LD_1LB---_0RE1RD_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RD_1RB---_0LE1LD_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
