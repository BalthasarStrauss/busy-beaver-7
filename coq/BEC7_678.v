(* BEC7_678.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 678) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_678_00 : ~halts (TM_from_str "1RB---_1LC1RB_1RD0LC_0LE0LA_1LD0RF_1RE0RG_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1LD0RC_0RE0RA_1RD0LF_1LE0LG_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_678_01 : ~halts (TM_from_str "1RB---_1LC1RE_1LD1RC_0RB0LD_1RA0RF_1RB0RG_0LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD1LC_0LB0RD_1LA0LF_1LB0LG_0RG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_678_02 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0RD_1RE0LD_0RB1RE_0LA1RG_0RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LF_1RD0LD_1LE0RD_0LB1LE_0RA1LG_0LF0LC")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_678_03 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_1RC0RD_0RB0LF_0LE1LC_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1RE0LD_1LC0LD_0LB0RF_0RE1RC_1LA0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_678_04 : ~halts (TM_from_str "1RB---_1LC1RG_1RD1LB_0LE0RD_1RC1LF_0LA1LG_1RF0LC") c0.
Proof. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=11 d1=11 *)
Lemma bec7_678_05 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RD_1LB0RD_1LA1LF_1RG0LC_0LC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_678_06 : ~halts (TM_from_str "1RB---_1RC0LE_1LC1RD_1LB0RD_1LA1LF_1LG1LB_1LB1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_678_07 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RF_0LG0RB_1LB1RD_0RC0RA_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_678_08 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0RG_1LF0LE_1LA1LE_1LB0LD_0RC0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat F G A [1] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=10 *)
Lemma bec7_678_09 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LC_0RE1LC_0LD1RA_1RG0RF_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RC_0LE1RC_0RD1LA_1LG0LF_1LE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C D [1;0] [1;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_678_10 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RD_0RB1RE_1LF1RE_1LB0LF_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LD_0LB1LE_1RF1LE_1RB0RF_0LA0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_678_11 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1LF_0LB1LE_0LF1LA_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_678_12 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1RF_1LE1RD_1LB0LE_0RA0RG_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD1LF_1RE1LD_1RB0RE_0LA0LG_0RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_678_13 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_1LE1RD_0LG0LF_0RD0LG_1LA0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_678_14 : ~halts (TM_from_str "1RB---_1RC1LF_0LD1RE_1LB1LD_1RC0RE_1LA0LG_1RC0LB") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_678_15 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0RB_1LE1RD_0LF0LE_1RB0LG_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_0LD0LB_1RE1LD_0RF0RE_1LB0RG_1RF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_678_16 : ~halts (TM_from_str "1RB---_1RC1RC_0LD1LC_0LF1LE_1LA1LF_1RG0LD_0RG0RE") c0.
Proof. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_678_17 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RG_1RB0LE_0LD1LC_1RC1RA_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LG_1LB0RE_0RD1RC_1LC1LA_1LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_678_18 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RC_0RE0LD_0LC1RF_0RB0LG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LC_0LE0RD_0RC1LF_0LB0RG_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_678_19 : ~halts (TM_from_str "1RB0LA_0LB0RC_1LD1RE_1LA1RD_1RF0RE_1RC0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB0LC_1RD1LE_1RA1LD_1LF0LE_1LC0LG_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_678_20 : ~halts (TM_from_str "1RB0LA_0LC1RD_---1LD_0LE0RG_1LF0RD_1LA0LB_0RD0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_678_21 : ~halts (TM_from_str "1RB0LA_0RC0RE_0LD0RD_1LA---_1LF0RG_1RG1LD_1RE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LE_0RD0LD_1RA---_1RF0LG_1LG1RD_1LE1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_678_22 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1LE_1LA0RA_0RE1RF_---1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1RE_1RA0LA_0LE1LF_---1LG_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_678_23 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_0LF0RG_1LB1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_0RF0LG_1RB1LF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_678_24 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_0LF0RG_1RB1RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_0RF0LG_1LB1LF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.
