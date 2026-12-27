(* BEC7_140.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 140) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_140_00 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1LF_0LB1LE_1LB1LA_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_140_01 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_0LE1RG_0LF1LE_1LA0LC_1RD0RE") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_140_02 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0RC_1LE0LA_0LF0RG_1LD0LG_1LB0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_140_03 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0LF0LE_0LD1LC_0RF1LA_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0RF0RE_0RD1RC_0LF1RA_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_140_04 : ~halts (TM_from_str "1RB0LA_0LB0RC_1RD1RG_0LE0RB_1LF0RD_1LA1RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB0LC_1LD1LG_0RE0LB_1RF0LD_1RA1LF_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=10 *)
Lemma bec7_140_05 : ~halts (TM_from_str "1RB0LA_0LC---_0RE1RD_1RC1LG_0LF0RG_1LA0RA_1LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_0LE1LD_1LC1RG_0RF0LG_1RA0LA_1RG0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat C A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_140_06 : ~halts (TM_from_str "1RB0LA_0LC0RC_0LF1RD_1RE---_0RB0RE_1RD1LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 4%nat G E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=10 *)
Lemma bec7_140_07 : ~halts (TM_from_str "1RB0LA_0LC0RD_0RG1LA_1RE0LC_1RF1RC_1RB1RE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LD_0LG1RA_1LE0RC_1LF1LC_1LB1LE_0LD---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat F A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=11 d1=01 *)
Lemma bec7_140_08 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RF1LA_0RE---_0LF0RC_1RG0RC_1LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LD_1LF1RA_0LE---_0RF0LC_1LG0LC_1RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A [1;1] [0;0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=01 *)
Lemma bec7_140_09 : ~halts (TM_from_str "1RB0LA_0LC0RE_---1LD_1LA1RG_1RD1RF_0RD0RB_1RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LE_---1RD_1RA1LG_1LD1LF_0LD0LB_1LD1RF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_140_10 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RD1LC_0RE0RB_1LA1RE_1RG1LA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1LD1RC_0LE0LB_1RA1LE_1LG1RA_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_140_11 : ~halts (TM_from_str "1RB0LA_0LC1RD_0RD1LA_1LE---_0RE0RF_1RB1RG_1RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LD_0LD1RA_1RE---_0LE0LF_1LB1LG_1LF1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_140_12 : ~halts (TM_from_str "1RB0LA_0LC1RD_1LD0RB_1LE0RG_1RF---_1LA0LG_0RD1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_140_13 : ~halts (TM_from_str "1RB0LA_0LC1RF_0LG0LD_1LE0RF_1RB---_1RC0RF_1LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=10 *)
Lemma bec7_140_14 : ~halts (TM_from_str "1RB0LA_0RC1RA_0LD1RE_1LA1RG_1LC0RF_1LG0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LA_0RD1LE_1RA1LG_1RC0LF_1RG0LG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_140_15 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0LE_1LA1RG_0RF0RA_1RD---_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0RE_1RA1LG_0LF0LA_1LD---_1RB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_140_16 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RE_1LA1RG_1RF0LE_0RD1LE_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LE_1RA1LG_1LF0RE_0LD1RE_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_140_17 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1LE_1LA0RA_0RF1RG_---1RE_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1RE_1RA0LA_0LF1LG_---1LE_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_140_18 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RD_1LA1RE_1LB0RG_---1RB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LD_1RA1LE_1RB0LG_---1LB_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_140_19 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RD_1LA1RE_1RB0LB_0RG1RB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LD_1RA1LE_1LB0RB_0LG1LB_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_140_20 : ~halts (TM_from_str "1RB0LA_1LC---_1LD1RC_1LE0LD_0RF0RA_0RG1RE_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_1RD1LC_1RE0RD_0LF0LA_0LG1LE_1RD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_140_21 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RE1LD_1RG1RF_1RE0RC_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LE1RD_1LG1LF_1LE0LC_0RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_140_22 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_1RG1RE_1LF0RC_1RB1RF_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_1LG1LE_1RF0LC_1LB1LF_1RB1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_140_23 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RG1LA_0RB1RE_1RF0RC_1RB1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LG1RA_0LB1LE_1LF0LC_1LB1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_140_24 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RE1LA_1RF1RC_0RF---_1LG0RF_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LD_0LE1RA_1LF1LC_0LF---_1RG0LF_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.
