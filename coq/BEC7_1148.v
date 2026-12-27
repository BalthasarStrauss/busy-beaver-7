(* BEC7_1148.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1148) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1148_00 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_0LE0RF_1RF0RG_1RE0RA_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_0RE0LF_1LF0LG_1LE0LA_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1148_01 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RD1RE_0RF0LG_1RA0RG_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LD1LE_0LF0RG_1LA0LG_1LF1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1148_02 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RD1RE_0RF1LG_1RA0RG_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LD1LE_0LF1RG_1LA0LG_1LF0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1148_03 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE1LG_1RA0RF_0LG0RC_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE1RG_1LA0LF_0RG0LC_1LD1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1148_04 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0LD_0LE0LF_1RF0RG_1RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0RD_0RE0RF_1LF0LG_1LG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1148_05 : ~halts (TM_from_str "1RB---_1LC1RE_0RD0LC_1LB1LE_1RB0RF_0RC0RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0LD0RC_1RB1RE_1LB0LF_0LC0LG_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1148_06 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1LA0RG_1RF1LE_0LG0RF_0RE0LA") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1148_07 : ~halts (TM_from_str "1RB---_1LC1RE_1LD1RC_0RB0LD_1RA0RF_0RG0RG_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_1RD1LC_0LB0RD_1LA0LF_0LG0LG_0RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1148_08 : ~halts (TM_from_str "1RB---_1LC1RG_1RD0LD_1LE1RD_1RF0LE_0LF0RA_0RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1LD0RD_1RE1LD_1LF0RE_0RF0LA_0LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1148_09 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0RB_1RD0LE_0LD1LF_0RG0RB_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RA_1RD0LB_1LD0RE_0RD1RF_0LG0LB_1LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1148_10 : ~halts (TM_from_str "1RB---_1RC0LE_1LD1LB_1RF0RE_0LB1RD_1LC0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_1RD1RB_1LF0LE_0RB1LD_1RC0LG_1LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1148_11 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RG_1RB1LE_0RA1LC_1LB1LF_0RC0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1148_12 : ~halts (TM_from_str "1RB---_1RC0RA_1LC1RD_0RB1RE_1LF1RE_0RG0LF_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RC1LD_0LB1LE_1RF1LE_0LG0RF_0RE1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1148_13 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_1LE1RD_1LF0LE_0RC1LF_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_1RE1LD_1RF0RE_0LC1RF_0LB1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1148_14 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RB_1RB0LE_0LD1LC_0LD1LG_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LB_1LB0RE_0RD1RC_0RD1RG_1LG1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1148_15 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RB_1RF0LE_0LD1LC_0LA1RG_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LB_1LF0RE_0RD1RC_0RA1LG_0RB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1148_16 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RC_0LD0LE_1RA1RC_1LG1RF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LC_0RD0RE_1LA1LC_1RG1LF_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1148_17 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0RF_1LE1RD_1LB0LE_1RB1LC_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD0LF_1RE1LD_1RB0RE_1LB1RC_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1148_18 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RF_0LE0RD_1LB1LF_1RC0LF_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LF_0RE0LD_1RB1RF_1LC0RF_1LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1148_19 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE0LG_0LF1RE_1RD1LF_1RC1LA") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1148_20 : ~halts (TM_from_str "1RB---_1RC1RC_1LD1RC_0LE0LD_1RF0RC_0RG0RA_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LC_1RD1LC_0RE0RD_1LF0LC_0LG0LA_1RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1148_21 : ~halts (TM_from_str "1RB---_1RC1RE_0LD0LE_1RF0LC_1RA1LD_0RF1RG_1LE0LB") c0.
Proof. solve_bec7_vm 500%N 0%nat C F F [0] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=001 *)
Lemma bec7_1148_22 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RA_1LE0LD_0LF0RG_1RG0RA_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LE_1RD1LA_1RE0RD_0RF0LG_1LG0LA_1LE0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1148_23 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0RF0LE_0LD1LC_1RB0RG_0LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0LF0RE_0RD1RC_1LB0LG_0RF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1148_24 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1RF0LE_0LD1LC_0RE0RD_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_1LF0RE_0RD1RC_0LE0LD_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
