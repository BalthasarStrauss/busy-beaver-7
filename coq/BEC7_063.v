(* BEC7_063.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 63) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_063_00 : ~halts (TM_from_str "1RB---_0LC0LF_0LD1LB_1RE1LD_0RA0RE_0LC0RG_1RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_063_01 : ~halts (TM_from_str "1RB---_0LC0RE_0RA1LD_0LC0LD_0RF1RC_1RG1RE_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_0LA1RD_0RC0RD_0LF1LC_1LG1LE_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_063_02 : ~halts (TM_from_str "1RB---_0LC1LE_1RD1LC_0RE0RD_1LF1RE_1LA0LG_0LC1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_063_03 : ~halts (TM_from_str "1RB---_0RC0LC_1LC0LD_1LE1LG_1RF1LD_0RC0RF_1LA0RG") c0.
Proof. solve_bec7_vm 1000%N 2%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_063_04 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0RB_1LE1RC_1LF0LE_0RG0LE_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1LD0LB_1RE1LC_1RF0RE_0LG0RE_0RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_063_05 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0RG_1LE1RD_0RA0LE_0LB1LF_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1LD0LG_1RE1LD_0LA0RE_0RB1RF_1RD1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_063_06 : ~halts (TM_from_str "1RB---_0RC1RA_0LD1RC_1RE1RF_1LD0LB_1LG0RF_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LA_0RD1LC_1LE1LF_1RD0RB_1RG0LF_0RG1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_063_07 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RE_0LE0LD_1LF1LC_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=10 d1=1 *)
Lemma bec7_063_08 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RA_1LE1RD_0LF0LE_1LB0LD_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LA_1RE1LD_0RF0RE_1RB0RD_0LB0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E F [1;0] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_063_09 : ~halts (TM_from_str "1RB---_1LC0LG_1LD0LB_1RE1LD_0LF0RE_0RD0LA_1LC---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_063_10 : ~halts (TM_from_str "1RB---_1LC1LE_1LD1LD_1LA0LG_1RF0LE_0RF0RB_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_063_11 : ~halts (TM_from_str "1RB---_1LC1RG_1LD1LC_1RE0LG_0LB1RF_1LA0RF_0LC0RE") c0.
Proof. solve_bec7_vm 500%N 4%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_063_12 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1RB_0LE1RD_1LF0RB_0RG0LF_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_0LD1LB_0RE1LD_1RF0LB_0LG0RF_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_063_13 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RB_0RF0LE_0LD1LC_0LC1LA_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LB_0LF0RE_0RD1RC_0RC1RA_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_063_14 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_1LE1RD_0RF0LE_0LC1RB_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LE_1RE1LD_0LF0RE_0RC1LB_0LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_063_15 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0RF_1LE1RD_1LB0LE_0LG1LC_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1LD0LF_1RE1LD_1RB0RE_0RG1RC_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_063_16 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_1LE1RD_0LG0LF_1RE0LG_1LA0RD") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_063_17 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1LC_0LB0RD_0LA0LF_1RC0LG_0LC1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_063_18 : ~halts (TM_from_str "1RB---_1RC1LG_1RD1LF_1RE1LD_0LC0RE_1LA0LG_1LF0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_063_19 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RC_0RE0LD_0LC1RF_0RB0RA_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LC_0LE0RD_0RC1LF_0LB0LA_0RF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_063_20 : ~halts (TM_from_str "1RB0LA_0LB1LC_1RD0LB_1RG1RE_0RF---_1RC0RF_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB1RC_1LD0RB_1LG1LE_0LF---_1LC0LF_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_063_21 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RD0RD_1LE1RF_1LA1RE_1RC0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LD_1LD0LD_1RE1LF_1RA1LE_1LC0LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_063_22 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1LE_1LE0RG_1RF0LC_---0RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1RE_1RE0LG_1LF0RC_---0LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_063_23 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RD_1LA1RE_1LF0RB_0RC1RF_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LD_1RA1LE_1RF0LB_0LC1LF_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_063_24 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA---_1RB1RF_0LC0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA---_1LB1LF_0RC0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.
