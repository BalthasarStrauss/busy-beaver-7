(* BEC7_614.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 614) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_614_00 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1RB_0LE0RB_1LF0LF_0RG0LE_0LC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_0LD1LB_0RE0LB_1RF0RF_0LG0RE_0RC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=- d1=10 *)
Lemma bec7_614_01 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RB_1LF0LE_0LD1LC_0LA1RG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LB_1RF0RE_0RD1RC_0RA1LG_1RD1LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_614_02 : ~halts (TM_from_str "1RB---_1RC0RF_1RD0LG_0RE1RD_1LF1RB_1LG1RA_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1LD0RG_0LE1LD_1RF1LB_1RG1LA_0LE0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D G C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_614_03 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RG_1LE1RD_0RF0LE_0LC1RC_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LG_1RE1LD_0LF0RE_0RC1LC_0LB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_614_04 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RA1LE_0LF0LE_1LG0LF_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_614_05 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RA1LE_1LA0LF_1LG0LB_0RF0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_614_06 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RA1LE_1RB0LF_0LG0LB_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_614_07 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RD_1RG0LE_1LD0LF_1RA1LE_1LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_1RD0LD_1LG0RE_1RD0RF_1LA1RE_1RG0LE")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B E (@nil Sym) (@nil Sym) [0;1;1;0] [0;1;0;0] [1;1;0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_614_08 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RG_1RB0LE_0LD1LC_0LG1RA_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LG_1LB0RE_0RD1RC_0RG1LA_1LC1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_614_09 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1RD_0RG1LE_0LF0LE_0RA1RC_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_0RD1LD_0LG1RE_0RF0RE_0LA1LC_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_614_10 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0RA_1LE1RC_1RG0LF_0RG0LE_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1LD0LA_1RE1LC_1LG0RF_0LG0RE_1RD0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_614_11 : ~halts (TM_from_str "1RB0LA_0LC0RG_---1LD_1RE0LC_1LF0RF_1LA1RF_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LG_---1RD_1LE0RC_1RF0LF_1RA1LF_1LD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_614_12 : ~halts (TM_from_str "1RB0LA_0LC1RB_0RE0RD_1RE---_1LF1RC_1RG0LG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LB_0LE0LD_1LE---_1RF1LC_1LG0RG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_614_13 : ~halts (TM_from_str "1RB0LA_0RC0LA_1LD1RE_0LD1LB_1RF---_1RG0RF_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RA_1RD1LE_0RD1RB_1LF---_1LG0LF_1RB0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC_POS mir=False T0=1000 bsz=0 qL=- d1=11 *)
Lemma bec7_614_14 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LC0LD_1RE0LF_1RB0LG_---1LD_1RE1LE") c0.
Proof. solve_becpos7_vm 1000%N 0%nat E B (@nil Sym) (@nil Sym) [1;0] [1;1] [1;0] (@nil Sym) 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_614_15 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD0RF_1LE0LG_0RB0LD_1LA1RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD0LF_1RE0RG_0LB0RD_1RA1LF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_614_16 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_---1RF_0LG0RD_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_---1LF_0RG0LD_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_614_17 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RG_1RD0RF_1LA1LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LG_1LD0LF_1RA1RE_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_614_18 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1LB_1RF0LD_1LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1RB_1LF0RD_1RD0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_614_19 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RE_1LB1RF_0LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LE_1RB1LF_0RD0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_614_20 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RG_1RB1RF_1LC---_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LG_1LB1LF_1RC---_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_614_21 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_1RB1RF_1LB0RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_1LB1LF_1RB0LD_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_614_22 : ~halts (TM_from_str "1RB0LA_1LC---_0RE1LD_0RE0LG_1RF1RE_1LG0RD_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_0LE1RD_0LE0RG_1LF1LE_1RG0LD_0LB1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_614_23 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RE0LD_1RF1LE_1LG0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LE0RD_1LF1RE_1RG0LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_614_24 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RG1LA_---1RE_0RF0RE_1LC1LA_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1LG1RA_---1LE_0LF0LE_1RC1RA_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A [1] [0] [1] [1] 5000%N. Qed.
