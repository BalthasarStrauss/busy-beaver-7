(* BEC7_500.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 500) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_500_00 : ~halts (TM_from_str "1RB---_0LC1LD_1LA0LB_1LC0RE_1RD1RF_1RD1LG_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_1RA0RB_1RC0LE_1LD1LF_1LD1RG_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_500_01 : ~halts (TM_from_str "1RB---_0LC1LD_1LA0LB_1LC0RE_1RD1RF_1RD1RG_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_1RA0RB_1RC0LE_1LD1LF_1LD1LG_1LE1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=0 d1=1 *)
Lemma bec7_500_02 : ~halts (TM_from_str "1RB---_0LC1LF_0LE1LD_0LC0LE_1RA1LC_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 2%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=1 *)
Lemma bec7_500_03 : ~halts (TM_from_str "1RB---_0RC0RF_1RD1RB_1LE1RD_1LB0LE_0RG0LD_1RD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1LD1LB_1RE1LD_1RB0RE_0LG0RD_1LD1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_500_04 : ~halts (TM_from_str "1RB---_0RC1RA_0LD0RF_1LE1RA_0RF0LE_1LD1RG_1RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_0RD0LF_1RE1LA_0LF0RE_1RD1LG_1LC0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_500_05 : ~halts (TM_from_str "1RB---_1LC0LE_1LA1LD_1LC0LD_1RF0LE_0RF0RG_0LA1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_500_06 : ~halts (TM_from_str "1RB---_1LC0LG_1LD1LC_1RE0RD_1RF1RD_1LF0LB_1LA1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_500_07 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0RB_0RF1RG_1LD1RF_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE0LB_0LF1LG_1RD1LF_0LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_500_08 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_1RF0RG_0RC0LG_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_1LF0LG_0LC0RG_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_500_09 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE1LD_1RF0RG_1LD---_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE1RD_1LF0LG_1RD---_0LA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=01 d1=01 *)
Lemma bec7_500_10 : ~halts (TM_from_str "1RB---_1LC1RE_0RD0LD_1LA0RC_1RF0LG_1RG0RC_1LE0LE") c0.
Proof. solve_bec7_vm 1000%N 4%nat G C C [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=0 d1=01 *)
Lemma bec7_500_11 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RG_1LD0LE_1LF0LF_1LB0LE_0RC0RA") c0.
Proof. solve_bec7_vm 500%N 4%nat F G C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_500_12 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RG_1LB0RE_1RD1RE_0LB1LD_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LG_1RB0LE_1LD1LE_0RB1RD_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=0 d1=01 *)
Lemma bec7_500_13 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RG_1LC1RE_1LF0LF_1LB0LE_0RC0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat F G C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=010 *)
Lemma bec7_500_14 : ~halts (TM_from_str "1RB---_1RC0LG_0RD0RC_1LE1RB_0LF0RG_1LB1LG_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_0LD0LC_1RE1LB_0RF0LG_1RB1RG_1RA1RE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat C F (@nil Sym) (@nil Sym) [0;1;1] [0;1;0] [1;1;0] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_500_15 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_0RE0LD_0LC1RF_1LE0RG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_0LE0RD_0RC1LF_1RE0LG_0RD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_500_16 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB0LE_1RB1RF_1LG0LF_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_500_17 : ~halts (TM_from_str "1RB---_1RC1LF_1LD0LC_0RE1LC_0LD1RA_1RE1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RF_1RD0RC_0LE1RC_0RD1LA_1LE1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_500_18 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0LA_0LE0RC_1LE1LF_0RB0LG_0LB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_500_19 : ~halts (TM_from_str "1RB---_1RC1RG_1RD1RC_1LE0RC_0LG0LF_0LE1LD_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1LD1LC_1RE0LC_0RG0RF_0RE1RD_0LA1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_500_20 : ~halts (TM_from_str "1RB0LA_0RC1RB_0LD1RG_0RE0RA_1LF0RD_1LA1RB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_0RD1LG_0LE0LA_1RF0LD_1RA1LB_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_500_21 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RE_1LA1RF_1RB1LF_1RG1LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LE_1RA1LF_1LB1RF_1LG1RA_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_500_22 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_1LB0RF_0RG1LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_1RB0LF_0LG1RF_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_500_23 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA---_0RG1RF_1RB0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA---_0LG1LF_1LB0RC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_500_24 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1LE_0RG1RF_1RB0RD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1RE_0LG1LF_1LB0LD_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.
