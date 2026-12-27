(* BEC7_051.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 51) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_051_00 : ~halts (TM_from_str "1RB---_0LC0RC_0LC0LD_1RE1LD_1RA0RF_1RG1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LC_0RC0RD_1LE1RD_1LA0LF_1LG1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_051_01 : ~halts (TM_from_str "1RB---_0RC0RB_1LC1RD_0RA1RE_0LF0LF_0LD1LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat F B B [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_051_02 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RC_0LD1RE_1LF1LA_1LA1LE_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD0LC_0RD1LE_1RF1RA_1RA1RE_0LC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_051_03 : ~halts (TM_from_str "1RB---_0RC1LG_1RD0LE_1RE0RE_0LF0RG_0RC1LF_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1LD0RE_1LE0LE_0RF0LG_0LC1RF_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_051_04 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0LB_0LE0LD_1LF1LC_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_051_05 : ~halts (TM_from_str "1RB---_1LC0LD_0LF1RD_1RE1LD_0RB0RE_0RG1LF_1LG1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_051_06 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1LD_0LB0RF_---1LF_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_051_07 : ~halts (TM_from_str "1RB---_1LC1LD_1RF1LA_0LB1RE_0RD0LB_1RG1LF_0RD0RG") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_051_08 : ~halts (TM_from_str "1RB---_1LC1RA_0LC1LD_1RD1RE_0RA1LF_0RG0RE_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RC1RD_1LD1LE_0LA1RF_0LG0LE_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_051_09 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_1RF0RG_0RC0RA_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_1LF0LG_0LC0LA_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_051_10 : ~halts (TM_from_str "1RB---_1LC1RG_1RE1LD_1RC0LB_1RF1LE_1RB0RF_0LD0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_051_11 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1RF_1LA1LD_0RE1RB_1RE0LG_0LF1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_051_12 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0RG_1LF0LE_0LA1LC_1LB0RC_0RC0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat F G C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_051_13 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RF_1LE1RD_1LF0LE_0RF1RG_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LF_1RE1LD_1RF0RE_0LF1LG_0LB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_051_14 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RF_1LE1RD_0RF0LE_0LD1RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LF_1RE1LD_0LF0RE_0RD1LG_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_051_15 : ~halts (TM_from_str "1RB---_1RC0RB_0LD1RA_1LF1LE_0LF0LF_1LG0LD_1RB1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat F B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_051_16 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RC_0LD0LE_1RA0RF_0LB1LB_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LC_0RD0RE_1LA0LF_0RB1RB_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_051_17 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_0LG0LE_0LD1RF_0RC0RA_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_0RG0RE_0RD1LF_0LC0LA_0RA1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_051_18 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1RB0LE_0LD1LC_0LG1RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1LB0RE_0RD1RC_0RG1LA_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_051_19 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1RC_1LE0LD_1RB0RG_0RE1RB_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD1LC_1RE0RD_1LB0LG_0LE1LB_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_051_20 : ~halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_1RE0RG_1RF1LB_1LA1RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LC_1LD1RA_1LE0LG_1LF1RB_1RA1LF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_051_21 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RE_1LA0RA_---1LF_1RF1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LE_1RA0LA_---1RF_1LF1LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_051_22 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RE_1LA0RA_1RF1LE_---1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LE_1RA0LA_1LF1RE_---1LG_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_051_23 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_0LF0RG_1LA0RF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_0RF0LG_1RA0LF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_051_24 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RE_1RB1RF_0LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LE_1LB1LF_0RD0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.
