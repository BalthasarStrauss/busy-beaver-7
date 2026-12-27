(* BEC7_2125.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2125) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2125_00 : ~halts (TM_from_str "1RB1LG_0RC0RB_1RD1LC_1LC0RE_0LA1LF_0RG---_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_2125_01 : ~halts (TM_from_str "1RB1LG_1LC---_0LG1LD_1RE1LD_0RF0RE_0LB0LA_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2125_02 : ~halts (TM_from_str "1RB1LG_1LC---_1LD1RC_0LE0LD_1RE0RF_0LG0RA_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC---_1RD1LC_0RE0RD_1LE0LF_0RG0LA_1LF0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2125_03 : ~halts (TM_from_str "1RB1LG_1RC0RB_0RD1RC_1LE1LD_1LF1LC_---0LG_1LA0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2125_04 : ~halts (TM_from_str "1RB1RA_1LC---_1LF1RD_1LE0RD_0LE0LF_1RG1LF_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC---_1RF1LD_1RE0LD_0RE0RF_1LG1RF_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2125_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LC1LD_1RF1LA_0LA1RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RC1RD_1LF1RA_0RA1LG_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2125_06 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF1RG_---1LA_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF1LG_---1RA_1RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_2125_07 : ~halts (TM_from_str "1RB1RA_1LC1LF_---1LD_1LE0LD_0RB1RG_0RE0RB_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RF_---1RD_1RE0RD_0LB1LG_0LE0LB_1LF1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2125_08 : ~halts (TM_from_str "1RB1RA_1RC1LA_1RD1RC_1LE0RC_1RA0LF_0LG1LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1RA_1LD1LC_1RE0LC_1LA0RF_0RG1RD_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2125_09 : ~halts (TM_from_str "1RB1RA_1RC1RA_1RD0LG_1LE0RC_1LG0LF_0LE1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC1LA_1LD0RG_1RE0LC_1RG0RF_0RE1RD_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2125_10 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RA_0LD1LE_1RF1RG_0RC1RF_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA---_1RD1LA_0RD1RE_1LF1LG_0LC1LF_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_2125_11 : ~halts (TM_from_str "1RB1RC_1RC0RF_0LC1LD_1LG0LE_1LA1RE_0RB1RG_0LD---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F B [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2125_12 : ~halts (TM_from_str "1RB1RD_0RC0RD_0RD---_1LE0RA_1LF1RE_1RG0LF_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LD_0LD---_1RE0LA_1RF1LE_1LG0RF_0RB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2125_13 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LD0RB_0RG0LE_0LD1LF_0RC---_1LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LB_1RD0LB_0LG0RE_0RD1RF_0LC---_1RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=- d1=1 *)
Lemma bec7_2125_14 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_0LD1RE_1LF0LE_1LA0LG_---1LE") c0.
Proof. solve_bec7_vm 1000%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2125_15 : ~halts (TM_from_str "1RB1RE_0LC---_0LE1LD_1LE0RG_0RF0LC_1RG0RA_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_0RE1RD_1RE0LG_0LF0RC_1LG0LA_1LD0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=00 d1=1 *)
Lemma bec7_2125_16 : ~halts (TM_from_str "1RB1RE_0RC1RA_1LD1RC_1LA1LG_1LF0RE_0LF0RC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LA_1RD1LC_1RA1RG_1RF0LE_0RF0LC_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2125_17 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RA0RD_1LB1RD_0RF0RD_---1RG_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_1LA0LD_1RB1LD_0LF0LD_---1LG_0RE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_2125_18 : ~halts (TM_from_str "1RB1RE_1LC1RB_0RD0LC_0LE1RA_1LF0RG_1LC0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LB_0LD0RC_0RE1LA_1RF0LG_1RC0LF_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2125_19 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LD0LC_1LE0RF_1RF0LC_---0RA_1RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LG_1RD0RC_1RE0LF_1LF0RC_---0LA_1LB1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_2125_20 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1RG_1LE0LE_1RF0LD_0RA1LB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD1LG_1RE0RE_1LF0RD_0LA1RB_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2125_21 : ~halts (TM_from_str "1RB1RF_0RC1RC_0RD1RG_1LE1RD_0LE1LA_1LE0RF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LC_0LD1LG_1RE1LD_0RE1RA_1RE0LF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2125_22 : ~halts (TM_from_str "1RB1RF_1LC1RE_0RF0LD_1RA0LC_1RB0RF_0RG---_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_0LF0RD_1LA0RC_1LB0LF_0LG---_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2125_23 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1LB_0RB0LD_---0RF_1RG0RA_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1RB_0LB0RD_---0LF_1LG0LA_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2125_24 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RF_1LE1RD_0RC0LE_1RC0RG_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LF_1RE1LD_0LC0RE_1LC0LG_1LF0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
