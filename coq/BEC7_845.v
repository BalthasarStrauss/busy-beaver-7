(* BEC7_845.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 845) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_845_00 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LC1LD_0RB1RF_1RA0RD_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_0RC1RD_0LB1LF_1LA0LD_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_845_01 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LE1RE_1LC0RF_1RA0RG_1RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RE1LE_1RC0LF_1LA0LG_1LF1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_845_02 : ~halts (TM_from_str "1RB---_1LC1RF_1LD1RC_1LE0LD_1RB0RG_0RE0RB_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RD1LC_1RE0RD_1LB0LG_0LE0LB_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_845_03 : ~halts (TM_from_str "1RB---_1RC---_1LD0LB_1LC1LE_1RG0LF_0LE1LF_0RG0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_845_04 : ~halts (TM_from_str "1RB---_1RC0LB_0LD1LF_0LA1LE_1LD0LB_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_845_05 : ~halts (TM_from_str "1RB---_1RC0LC_1RD0RA_1LE1RB_1LF0LE_0LG0LG_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_1LD0LA_1RE1LB_1RF0RE_0RG0RG_1RB0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=01 d1=1 *)
Lemma bec7_845_06 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RB_1LE1RD_0LF0LE_0RB0LG_1LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_0LD0LB_1RE1LD_0RF0RE_0LB0RG_1RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E G [0;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_845_07 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RB_0LE0LD_1RF1LE_1LE0RG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LB_0RE0RD_1LF1RE_1RE0LG_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_845_08 : ~halts (TM_from_str "1RB---_1RC0RD_0RD1RC_1LE0RG_1LF1LA_0RE0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0LD1LC_1RE0LG_1RF1RA_0LE0RF_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_845_09 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RB_1LE0LD_1LB1LC_1RA1RG_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LB_1RE0RD_1RB1RC_1LA1LG_0LD0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_845_10 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RB_1LE0LE_0RF0LD_1RD1RA_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LB_1RE0RE_0LF0RD_1LD1LA_0LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_845_11 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_1RB1RE_1LF1LG_1LA0LE_1LF0LF") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_845_12 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_0RE1RD_1LF0RD_0LG0LA_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LB_0LE1LD_1RF0LD_0RG0RA_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_845_13 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_1RF0LE_0LD1LF_1RG1LE_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LB_1LF0RE_0RD1RF_1LG1RE_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_845_14 : ~halts (TM_from_str "1RB---_1RC1RB_1LD1RB_1RE1RD_1LF0RD_0RA0LG_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD1LB_1LE1LD_1RF0LD_0LA0RG_0RF1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_845_15 : ~halts (TM_from_str "1RB---_1RC1RD_1LD1RA_1RG0LE_1LF0LB_0RB0LF_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1RD1LA_1LG0RE_1RF0RB_0LB0RF_1LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_845_16 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1RC0LE_0LG1LC_1RC1RA_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1LC0RE_0RG1RC_1LC1LA_1LD0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_845_17 : ~halts (TM_from_str "1RB0LA_0LC1LD_1RD1LA_1RF1RE_0RG0RC_1RB1RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1RD_1LD1RA_1LF1LE_0LG0LC_1LB1LD_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_845_18 : ~halts (TM_from_str "1RB0LA_0LC1RC_1LD1LA_0RG0RE_1RB1RF_1RE1RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LC_1RD1RA_0LG0LE_1LB1LF_1LE1LD_0LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_845_19 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_1RB0RF_0RE0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_1LB0LF_0LE0LG_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_845_20 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA---_1RB1RF_1LB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA---_1LB1LF_1RB0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_845_21 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0LF_0RF0RD_1LG0RA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0RF_0LF0LD_1RG0LA_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_845_22 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0LF_0RG0RD_1RE---_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0RF_0LG0LD_1LE---_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_845_23 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0LF_1RB0RD_1RG0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0RF_1LB0LD_1LG0LE_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_845_24 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_0LD1RF_1LB0RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_0RD1LF_1RB0LG_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.
