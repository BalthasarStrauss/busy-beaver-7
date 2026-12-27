(* BEC7_1530.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1530) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1530_00 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1LE_0LE1RA_1LC0LE_1RG0RF_1LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_0LD1RE_0RE1LA_1RC0RE_1LG0LF_1RE1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F E C [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1530_01 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_0LE0LD_1RE0RB_1LD1LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LG_0RE0RD_1LE0LB_1RD1RA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_1530_02 : ~halts (TM_from_str "1RB---_1RC0RG_0RD1RB_1LE1RC_0LF1LE_0RB0LE_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_0LD1LB_1RE1LC_0RF1RE_0LB0RE_0LA1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F E [1] [0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1530_03 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RA0RE_0LF0LF_1LG0LE_1LA0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_1530_04 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF0RD_1LG0LF_1LA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1530_05 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RF1LE_1LA0LC_1RG0LB_1LF1RC") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_1530_06 : ~halts (TM_from_str "1RB---_1RC1RA_0LD1RD_0RG1LE_0LF0LE_0RA1LE_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_0RD1LD_0LG1RE_0RF0RE_0LA1RE_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1530_07 : ~halts (TM_from_str "1RB---_1RC1RE_1RD1RF_0LE0LG_1LG1LF_1RC0LF_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LE_1LD1LF_0RE0RG_1RG1RF_1LC0RF_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1530_08 : ~halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_1RE1LF_1RB0RB_0RG1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LC_1LD1RA_1LE1RF_1LB0LB_0LG1LF_0LE---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat E A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1530_09 : ~halts (TM_from_str "1RB0LA_0RC1LD_1LD1RE_1LA1RD_---0RF_1RG0RE_1LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RD_1RD1LE_1RA1LD_---0LF_1LG0LE_1RG0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1530_10 : ~halts (TM_from_str "1RB0LA_0RC1LG_1LD1RE_1LA1RD_1RF0RE_1LB1LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RG_1RD1LE_1RA1LD_1LF0LE_1RB1RA_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1530_11 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RE_1LA1RG_1RF0LE_0RD0LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LE_1RA1LG_1LF0RE_0LD0RG_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=11 *)
Lemma bec7_1530_12 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0LF_1RG0RD_0LC0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0RF_1LG0LD_0RC0LA_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1530_13 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RF_---1RF_1RB0RG_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LF_---1LF_1LB0LG_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1530_14 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RF_0LG0RD_---0RE_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LF_0RG0LD_---0LE_1RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=10 *)
Lemma bec7_1530_15 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RB_1RB0RF_0RG---_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LB_1LB0LF_0LG---_1RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1530_16 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA1LD_0LF0RF_0RG1RA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA1RD_0RF0LF_0LG1LA_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1530_17 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RG_0RE0RD_1LF1RA_1LA1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_0RD1LG_0LE0LD_1RF1LA_1RA1LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1530_18 : ~halts (TM_from_str "1RB0LA_0RC1RG_1LD1RE_1LA0RA_---1RF_1RB0RD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_1RD1LE_1RA0LA_---1LF_1LB0LD_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1530_19 : ~halts (TM_from_str "1RB0LA_1LC---_1RF1LD_0RD0LE_0RC1LA_1RG1RF_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_1LF1RD_0LD0RE_0LC1RA_1LG1LF_1RE0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1530_20 : ~halts (TM_from_str "1RB0LA_1LC0LD_---1LA_1RB1RE_0RF0LF_0RD1RG_1RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RD_---1RA_1LB1LE_0LF0RF_0LD1LG_1LD0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1530_21 : ~halts (TM_from_str "1RB0LB_1LC0LB_0RC1RD_0RE1LA_1RG0RF_1RE---_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0RB_0LC1LD_0LE1RA_1LG0LF_1LE---_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1530_22 : ~halts (TM_from_str "1RB0LC_0LC1RE_0LG1LD_1LA0RF_1LE1RA_1RD1RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LE_0RG1RD_1RA0LF_1RE1LA_1LD1LF_---0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F C G [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1530_23 : ~halts (TM_from_str "1RB0LC_0RC0LE_1LD1RA_1LB0RG_0LB1RF_0LD---_1RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0RE_1RD1LA_1RB0LG_0RB1LF_0RD---_1LD1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1530_24 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD1RD_1LE0RF_1RA0LE_0RD1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD1LD_1RE0LF_1LA0RE_0LD1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
