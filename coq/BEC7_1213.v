(* BEC7_1213.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1213) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1213_00 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1RE1LD_0RF1RG_1LF0LD_1LA0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=1 d1=1 *)
Lemma bec7_1213_01 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_0LE0LF_1LA1LD_1LG0RB_0LE0RD") c0.
Proof. solve_bec7_vm 1000%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1213_02 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_1LE0LG_1LA0LF_1LD0RB_0LF0LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_1213_03 : ~halts (TM_from_str "1RB---_1RC1RA_0LD1LF_1RF1LE_1RB0LE_1RB0RG_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_0RD1RF_1LF1RE_1LB0RE_1LB0LG_0LA1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_1213_04 : ~halts (TM_from_str "1RB---_1RC1RA_0LD1RD_0RG1RE_0LF0LE_0RA1LE_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_0RD1LD_0LG1LE_0RF0RE_0LA1RE_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1213_05 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LD_1LE1LC_1RG0LF_0LE0LD_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1213_06 : ~halts (TM_from_str "1RB---_1RC1RE_0LD0LB_1LA1LD_0RE1RF_1LC1LG_1RE0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=10 *)
Lemma bec7_1213_07 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RA_0RF1LE_1LD0LE_1LG0RF_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_0RD0LA_0LF1RE_1RD0RE_1RG0LF_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_1213_08 : ~halts (TM_from_str "1RB0LA_0LC0RB_1RD1LB_0RD1RE_1LF0RG_1LA1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LB_1LD1RB_0LD1LE_1RF0LG_1RA1LF_0RB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_1213_09 : ~halts (TM_from_str "1RB0LA_0RC0RE_0LD0RD_1LA1RG_1RF0RF_1RG---_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LE_0RD0LD_1RA1LG_1LF0LF_1LG---_1LD0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_1213_10 : ~halts (TM_from_str "1RB0LA_0RC1LF_1LD1RB_0LE---_0RG1LA_1RD1RG_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RF_1RD1LB_0RE---_0LG1RA_1LD1LG_1LF0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1213_11 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RB_1RB0RF_1RG1LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LB_1LB0LF_1LG1RB_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1213_12 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA1LB_1RB0RF_1RG1LB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA1RB_1LB0LF_1LG1RB_1RF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1213_13 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA1LD_1RB0RF_0RG---_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA1RD_1LB0LF_0LG---_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1213_14 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_---1RF_1LB0RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_---1LF_1RB0LD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1213_15 : ~halts (TM_from_str "1RB0LA_1LC0RB_0RC1RD_1RF0LE_---1LD_1RG0RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LB_0LC1LD_1LF0RE_---1RD_1LG0LG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1213_16 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1LF0RC_1RB1RG_1RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1RF0LC_1LB1LG_1LF0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1213_17 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RG0RD_0RC0LE_1LA1RE_1RC---_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_1LG0LD_0LC0RE_1RA1LE_1LC---_1RE0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=0001 *)
Lemma bec7_1213_18 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LE1LA_1RF0LE_0LA0RF_1RG---_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LD_1RE1RA_1LF0RE_0RA0LF_1LG---_0LC0LE")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat D A A (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1213_19 : ~halts (TM_from_str "1RB0LA_1LC1RG_1RD0LB_1LB0RE_0RF1RD_---0RD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LG_1LD0RB_1RB0LE_0LF1LD_---0LD_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_1213_20 : ~halts (TM_from_str "1RB0LA_1RC---_0RD1RG_0LE0RF_1LA0RA_1LF0RE_1RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_0LD1LG_0RE0LF_1RA0LA_1RF0LE_1LC1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=01 *)
Lemma bec7_1213_21 : ~halts (TM_from_str "1RB0LA_1RC1LE_0RD---_1LA1RF_1LA0LB_1RD1RG_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1RE_0LD---_1RA1LF_1RA0RB_1LD1LG_1RB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1213_22 : ~halts (TM_from_str "1RB0LA_1RC1RB_0LD0RF_1RG0RE_1LF0RD_1LA1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LB_0RD0LF_1LG0LE_1RF0LD_1RA1LE_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1213_23 : ~halts (TM_from_str "1RB0LB_1RC0LB_1RD0RC_0RE1RE_0LF1LG_1LD---_0LA1LE") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1213_24 : ~halts (TM_from_str "1RB0LB_1RC1RE_1RD0RC_0RE0RG_1LF0RE_0LF0LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LE_1LD0LC_0LE0LG_1RF0LE_0RF0RA_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
