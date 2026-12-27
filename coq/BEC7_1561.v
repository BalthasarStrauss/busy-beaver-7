(* BEC7_1561.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1561) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1561_00 : ~halts (TM_from_str "1RB---_1LC1RA_0LD0LC_1RE1LD_1RF0RG_0LE1RG_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RD0RC_1LE1RD_1LF0LG_0RE1LG_0LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1561_01 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0RB_0RF1RG_1LD1RF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE0LB_0LF1LG_1RD1LF_0RG0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1561_02 : ~halts (TM_from_str "1RB---_1LC1RB_0LD0LC_1RE0RB_0RF1RG_1LD1RF_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RD0RC_1LE0LB_0LF1LG_1RD1LF_0LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1561_03 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LD_0RB0RD_1LF0LC_0RG0LD_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RD_0LB0LD_1RF0RC_0LG0RD_0LA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E C [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1561_04 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0LD_1LE1LG_1RF1LC_1RB0RF_0LC0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1561_05 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_1LE1RD_1LF0LE_0RC0LE_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_1RE1LD_1RF0RE_0LC0RE_0LB0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_1561_06 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1RB_0LE0RB_1LF---_0RG0LF_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_0LD1LB_0RE0LB_1RF---_0LG0RF_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1561_07 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RB_0RE0LD_1LC1RE_1LE0RG_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LB_0LE0RD_1RC1LE_1RE0LG_1RB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1561_08 : ~halts (TM_from_str "1RB---_1RC0RG_0LD0LG_1RA1RE_1LF0RE_0LF0LD_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0RD0RG_1LA1LE_1RF0LE_0RF0RD_1RD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1561_09 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_0LF0LE_0LD1LC_0RA1RG_1RG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LB_0RF0RE_0RD1RC_0LA1LG_1LG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=10 *)
Lemma bec7_1561_10 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1LF_1RF1LE_1RB0LE_1RB0RG_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_0RD1RF_1LF1RE_1LB0RE_1LB0LG_0LA1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1561_11 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1RF0LE_0LD1LC_1LE0RC_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_1LF0RE_0RD1RC_1RE0LC_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1561_12 : ~halts (TM_from_str "1RB0LA_0LC---_0RD1RC_1LE1RF_1LA0RF_1RC1RG_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_0LD1LC_1RE1LF_1RA0LF_1LC1LG_0RD0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_1561_13 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD1RB_0LE---_1LA0RD_1RG1LC_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD1LB_0RE---_1RA0LD_1LG1RC_1LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1561_14 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1LE_1LA1RG_0RF0RA_---1RD_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1RE_1RA1LG_0LF0LA_---1LD_1RB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1561_15 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0LF_1RF0RD_0RG---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0RF_1LF0LD_0LG---_0RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1561_16 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_---0LF_1RG1RF_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_---0RF_1LG1LF_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1561_17 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_1RG0RF_1LA0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_1LG0LF_1RA0RE_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1561_18 : ~halts (TM_from_str "1RB0LA_1LB1LC_0RD1RG_1RF1RE_---0RC_0LC0RD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB1RC_0LD1LG_1LF1LE_---0LC_0RC0LD_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1561_19 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0RD_1RF0RF_0LC0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE0LD_1LF0LF_0RC0LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_1561_20 : ~halts (TM_from_str "1RB0LA_1LC1RG_0RD1RC_1LE1RE_1LA0RF_0RE0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LG_0LD1LC_1RE1LE_1RA0LF_0LE0LE_1RA---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1561_21 : ~halts (TM_from_str "1RB0LA_1RC0RD_1LD0RG_1RF1LE_0RC0LD_0RG---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LD_1RD0LG_1LF1RE_0LC0RD_0LG---_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1561_22 : ~halts (TM_from_str "1RB0LA_1RC1RF_0LD1LE_1RG1LA_1LA0RE_1RB0RD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LF_0RD1RE_1LG1RA_1RA0LE_1LB0LD_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1561_23 : ~halts (TM_from_str "1RB0LB_1LC1RD_0LE1RD_0LF0RC_1LA---_1RG1LF_1LE0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1561_24 : ~halts (TM_from_str "1RB0LB_1RC1RF_0RD---_1RE0RC_1LB1RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LF_0LD---_1LE0LC_1RB1LC_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
