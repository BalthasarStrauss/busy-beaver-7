(* BEC7_372.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 372) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_372_00 : ~halts (TM_from_str "1RB---_1RC0LE_1LC1LD_1LF0LE_0LB0RF_1RG1LF_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_372_01 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RD_1LE1RD_0RF0LE_0LD1RG_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LD_1RE1LD_0LF0RE_0RD1LG_0LB0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_372_02 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_1LE1RD_1LF0LE_0RF1RG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_1RE1LD_1RF0RE_0LF1LG_0LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_372_03 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1LG_1LE1RD_0RF0LE_0LD1RG_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1LD1RG_1RE1LD_0LF0RE_0RD1LG_0LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_372_04 : ~halts (TM_from_str "1RB---_1RC0RA_1RD1RG_1LE1RD_1LF0LE_0RF1RG_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1LD1LG_1RE1LD_1RF0RE_0LF1LG_0LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_372_05 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LG_0LA1LE_0LF0RB_0RC1LF_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_372_06 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RF_1LE1RD_0RF0LE_0LC1RB_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LF_1RE1LD_0LF0RE_0RC1LB_0LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_372_07 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_1LE1RD_1LB0LE_0RB1LD_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LF_1RE1LD_1RB0RE_0LB1RD_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_372_08 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RF_1LE1RD_1LB0LE_0RB0LE_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LF_1RE1LD_1RB0RE_0LB0RE_0LA0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_372_09 : ~halts (TM_from_str "1RB---_1RC1LF_0LD1RG_0RB1LE_1LB1LD_1LA0LB_0LD0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat E G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_372_10 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RC_0RE0LD_0LC1RF_0RG1RG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1RD1LC_0LE0RD_0RC1LF_0LG1LG_0RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_372_11 : ~halts (TM_from_str "1RB---_1RC1RC_0LD0RF_1LE1LD_1RF0LC_0LB1RG_1LA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_372_12 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0RC_1LF1LE_1RB0LE_1RB0RG_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_0RD0LC_1RF1RE_1LB0RE_1LB0LG_0LA0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_372_13 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1RB0LE_0LD1LC_0LG1RA_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1LB0RE_0RD1RC_0RG1LA_0LE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_372_14 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1RF_0RA1LE_0LD0LE_1LC0RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_0RD1LF_0LA1RE_0RD0RE_1RC0LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_372_15 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0RF0LE_0LD1LC_0RA0LB_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0LF0RE_0RD1RC_0LA0RB_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_372_16 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0RF0LE_0LD1LC_1RB0RG_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0LF0RE_0RD1RC_1LB0LG_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_372_17 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RC_1LE0LD_0RE1RF_0RB0LC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LC_1RE0RD_0LE1LF_0LB0RC_0RG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_372_18 : ~halts (TM_from_str "1RB0LA_0LC0RE_---1LD_1LA1RG_0RG0RF_1LA1RB_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_---1RD_1RA1LG_0LG0LF_1RA1LB_1LD0RB")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_372_19 : ~halts (TM_from_str "1RB0LA_0RC0RE_1LD1RB_0LE---_1RF1LA_1RD1RG_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LE_1RD1LB_0RE---_1LF1RA_1LD1LG_1LF1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_372_20 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RE_1LA0RA_---1RF_1LB0RD_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LE_1RA0LA_---1LF_1RB0LD_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_372_21 : ~halts (TM_from_str "1RB0LA_0RC1LE_1LD1LE_1LA1RD_1LC0RF_---1RG_1RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RE_1RD1RE_1RA1LD_1RC0LF_---1LG_1LE1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_372_22 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0LC_1LA1RE_1LB0RF_1RD0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0RC_1RA1LE_1RB0LF_1LD0LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_372_23 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_---1RF_1LB0LG_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_---1LF_1RB0RG_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_372_24 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RF_0LG0RD_---0LG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LF_0RG0LD_---0RG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.
