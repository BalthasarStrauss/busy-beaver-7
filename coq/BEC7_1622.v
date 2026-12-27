(* BEC7_1622.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1622) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1622_00 : ~halts (TM_from_str "1RB---_1RC1RE_0LD0LC_1RF0RE_1LC1RE_0RG0RA_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LE_0RD0RC_1LF0LE_1RC1LE_0LG0LA_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1622_01 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0RF0LE_0LD1LC_1RB1LF_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0LF0RE_0RD1RC_1LB1RF_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1622_02 : ~halts (TM_from_str "1RB0LA_0LC---_0RD1RC_1LE1RF_1LA0RG_0RE1RG_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_0LD1LC_1RE1LF_1RA0LG_0LE1LG_1LC0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1622_03 : ~halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_1RE0RG_1LF0RC_1LA1RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LC_1LD1RA_1LE0LG_1RF0LC_1RA1LF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1622_04 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RG0RD_1LE1RF_1LA1RE_1RC0RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LD_1LG0LD_1RE1LF_1RA1LE_1LC0LF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1622_05 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RE_1LA0RE_1RG1RF_1LG0RD_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_1RD1LE_1RA0LE_1LG1LF_1RG0LD_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1622_06 : ~halts (TM_from_str "1RB0LA_0RC1LD_0LD1RE_1LA1RD_0RF---_1RG0RE_1LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RD_0RD1LE_1RA1LD_0LF---_1LG0LE_1RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1622_07 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RD_1RF0LC_0LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LD_1LF0RC_0RD0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1622_08 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1LF_0RD0LC_1RF0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1RF_0LD0RC_1LF0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1622_09 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1LE_1LA1RF_0RD1LE_1RE0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_0RD1RE_1RA1LF_0LD1RE_1LE0LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1622_10 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA0LC_1RB1RF_1LB0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA0RC_1LB1LF_1RB0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_1622_11 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD0RE_1LA---_1LA0RF_1RB1LG_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_0RD0LE_1RA---_1RA0LF_1LB1RG_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1622_12 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_1RB1RF_0LC0RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_1LB1LF_0RC0LD_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1622_13 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_0LF0RC_1RB1RG_1LF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_0RF0LC_1LB1LG_1RF1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1622_14 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1RF0RG_1RB1RF_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1LF0LG_1LB1LF_---1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1622_15 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RG1LA_1LC1RE_1LF0RC_1RB1RF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LG1RA_1RC1LE_1RF0LC_1LB1LF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1622_16 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RB1LA_0RF1RE_1LF0RG_1RB1RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1LB1RA_0LF1LE_1RF0LG_1LB1LF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1622_17 : ~halts (TM_from_str "1RB0LA_1LC0RE_---0RD_0RG1LE_1LA1RF_1RG1RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_---0LD_0LG1RE_1RA1LF_1LG1LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1622_18 : ~halts (TM_from_str "1RB0LA_1LC1RB_0RD0LC_1RE0RF_1LA0RD_1LA1RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LB_0LD0RC_1LE0LF_1RA0LD_1RA1LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1622_19 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD0RA_1LE1RD_1LF0LE_1RC0LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LG_1LD0LA_1RE1LD_1RF0RE_1LC0RE_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1622_20 : ~halts (TM_from_str "1RB0LB_0LC1LB_1LD1RC_1RE1LA_1RF1LE_0RG0RF_---1RC") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1622_21 : ~halts (TM_from_str "1RB0LB_1LA1LC_---1LD_1RE0LG_0RE0RF_1LF1LG_0LD1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1622_22 : ~halts (TM_from_str "1RB0LB_1LC0RA_0LC1LD_1LE0LG_1RF0LE_0RF0RB_1RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1622_23 : ~halts (TM_from_str "1RB0LC_0LB1LA_1RD1RG_1RE1RF_---0RF_1LC1RD_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RB1RA_1LD1LG_1LE1LF_---0LF_1RC1LD_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1622_24 : ~halts (TM_from_str "1RB0LC_0LC0RA_1LE1LD_1LC---_1LF0LC_1RG0LF_0RG0RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
