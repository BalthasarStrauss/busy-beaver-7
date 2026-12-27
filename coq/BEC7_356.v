(* BEC7_356.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 356) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_356_00 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_1LE1RD_1LF0LE_0RC0LE_0RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_1RE1LD_1RF0RE_0LC0RE_0LB1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_356_01 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LF_1RG1LE_0RE1LF_0LC0RA_1RB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G B B [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_356_02 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1RB_0LE0RB_1LF0LF_0RG0LE_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_0LD1LB_0RE0LB_1RF0RF_0LG0RE_0RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_356_03 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1RC_1LE0RG_1LF0RG_1RC0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_0LD1LC_1RE0LG_1RF0LG_1LC0RF_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_356_04 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RC_0LD1LE_1LA1LF_1LE1LA_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LC_0RD1RE_1RA1RF_1RE1RA_1RB0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_356_05 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0LF_0LB1RE_0LA1LE_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_356_06 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_1LE0LF_1LA1LF_0LD0RG_0RB0RD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_356_07 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_1LE1RF_1RD1LE_1RD0LG_1LA1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_356_08 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RC_1LE1RG_0RF1LE_1LA1LG_1RD0LF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_356_09 : ~halts (TM_from_str "1RB---_1RC1LD_0LB0RF_1LE1LD_1RF0LC_0LB1RG_0LA0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat D G G [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_356_10 : ~halts (TM_from_str "1RB0LA_0LC0LG_0RF1LD_1RE0RB_1RG1RF_0RD---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RG_0LF1RD_1LE0LB_1LG1LF_0LD---_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_356_11 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RF1LD_1LA1RE_1RD1LF_1RE0RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LD_1LF1RD_1RA1LE_1LD1RF_1LE0LG_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_356_12 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1LF_0RD0LC_1RG0RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1RF_0LD0RC_1LG0LA_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_356_13 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RB_1RF0LC_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA1LB_1LF0RC_1RB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_356_14 : ~halts (TM_from_str "1RB0LA_0RC1RG_1RD1LE_1LC0RE_0LF---_1LA0LF_0RG1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat F G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_356_15 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1RF1RG_1RB1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1LF1LG_1LB1LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_356_16 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_1LG1RE_1LF0RC_1RB1RF_0RG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_1RG1LE_1RF0LC_1LB1LF_0LG0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_356_17 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_1RG1RE_1RF0RC_1RB1RF_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_1LG1LE_1LF0LC_1LB1LF_1RB0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_356_18 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RF0LD_0RE0LC_1LA1RE_1RC1RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_0LF0RD_0LE0RC_1RA1LE_1LC1LG_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_356_19 : ~halts (TM_from_str "1RB0LA_1RC1LG_0LD1RE_1LE0RD_1LA0RF_0RG---_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1RG_0RD1LE_1RE0LD_1RA0LF_0LG---_0LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=01 *)
Lemma bec7_356_20 : ~halts (TM_from_str "1RB0LB_0RC---_1LD0RF_1LE1LB_0LE0LA_0RD1RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC---_1RD0LF_1RE1RB_0RE0RA_0LD1LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F E A [1] [0] [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_356_21 : ~halts (TM_from_str "1RB0LB_0RC1LA_1RD---_1LB0RE_1RF1LE_1LG0RF_0LG1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RA_1LD---_1RB0LE_1LF1RE_1RG0LF_0RG1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_356_22 : ~halts (TM_from_str "1RB0LB_0RC1LA_1RD1RG_1LB1RE_1LF0RE_0LF0RC_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1RA_1LD1LG_1RB1LE_1RF0LE_0RF0LC_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_356_23 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD0LC_1LA0RE_1LF0RG_1LC1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC1LF_1LD0RC_1RA0LE_1RF0LG_1RC1LF_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_356_24 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD1LC_1RE---_1RF0LE_0RF1RG_1LA1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
