(* BEC7_1081.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1081) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1081_00 : ~halts (TM_from_str "1RB---_0LC0RG_1LD1RC_1LE1RD_1RF0LE_0LB0LG_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1RD1LC_1RE1LD_1LF0RE_0RB0RG_0LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1081_01 : ~halts (TM_from_str "1RB---_0LC1LC_1RA1LD_1LB0RE_0RD1RF_1RD0LG_1LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1081_02 : ~halts (TM_from_str "1RB---_0LC1RA_1RC1RD_1LE0RD_0LE1LF_1RG0LF_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LA_1LC1LD_1RE0LD_0RE1RF_1LG0RF_0LC0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1081_03 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0RC_0LD1LE_1RF0LG_1LC1RE_1RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_1RD0LC_0RD1RE_1LF0RG_1RC1LE_1LA1RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1081_04 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1RA_0LE1LD_1RA1LF_1RD0LG_0LF1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1081_05 : ~halts (TM_from_str "1RB---_0RC0RD_0RD0RG_1LE0LA_1LF1RE_0LB0LF_1RD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_0LD0LG_1RE0RA_1RF1LE_0RB0RF_1LD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1081_06 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RF_1LE0RA_1LB0LE_0LB1RG_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LF_1RE0LA_1RB0RE_0RB1LG_0RG0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1081_07 : ~halts (TM_from_str "1RB---_1LC0LG_0RC1RD_0RA1RE_1LF1RE_1LC0LF_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0LC1LD_0LA1LE_1RF1LE_1RC0RF_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1081_08 : ~halts (TM_from_str "1RB---_1LC0RE_0LC0LD_1RD1RB_0RB1LF_0RF1RG_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RC0RD_1LD1LB_0LB1RF_0LF1LG_0LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1081_09 : ~halts (TM_from_str "1RB---_1LC0RE_0RE1RD_1LF1RC_1LD0RG_1RC0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0LE1LD_1RF1LC_1RD0LG_1LC0RF_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1081_10 : ~halts (TM_from_str "1RB---_1LC0RG_0LF1RD_1LE1RD_0LF0LE_1RF0RB_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RF1LD_1RE1LD_0RF0RE_1LF0LB_1LA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1081_11 : ~halts (TM_from_str "1RB---_1LC1LB_1RD0LB_1LF0RE_0RD1RE_1LG1LA_1LF0LC") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1081_12 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_0RE1RG_1RD0RF_0RB---_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_0LE1LG_1LD0LF_0LB---_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1081_13 : ~halts (TM_from_str "1RB---_1LC1RA_1LB0RD_1LE1RD_1RF0LE_0LG0RC_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1RB0LD_1RE1LD_1LF0RE_0RG0LC_1RA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1081_14 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RD1RE_0RF0LE_0RG0LA_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LD1LE_0LF0RE_0LG0RA_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1081_15 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_0RE1LB_1RA1RF_0RE0LG_0RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_0LE1RB_1LA1LF_0LE0RG_0LC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1081_16 : ~halts (TM_from_str "1RB---_1LC1RB_1LD0LC_1RE0LD_1LG1RF_0RC0RA_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RD0RC_1LE0RD_1RG1LF_0LC0LA_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1081_17 : ~halts (TM_from_str "1RB---_1LC1RF_1LA0LD_1RE1LD_0LF0RE_0RD1LG_0LC1RG") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1081_18 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RF_1LE1RD_0LF0LE_1RC0LG_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LF_1RE1LD_0RF0RE_1LC0RG_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1081_19 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RB_0LE0LD_1RF1LE_1RG0RG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LB_0RE0RD_1LF1RE_1LG0LG_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1081_20 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RA1LE_1LA1LF_1RG0RE_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1081_21 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0RC_0LE1RB_1LF1LA_0LB0LE_1LB0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1081_22 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1RB0LE_0LD1LC_0LG1RA_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1LB0RE_0RD1RC_0RG1LA_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1081_23 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1RB0LE_0LD1LC_0RG1RA_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1LB0RE_0RD1RC_0LG1LA_0RB1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1081_24 : ~halts (TM_from_str "1RB---_1RC1RF_1RD1RA_1LE0RG_0LE1LB_0LD0RD_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1LD1LA_1RE0LG_0RE1RB_0RD0LD_0LD1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.
