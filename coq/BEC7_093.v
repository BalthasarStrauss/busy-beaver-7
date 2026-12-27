(* BEC7_093.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 93) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_093_00 : ~halts (TM_from_str "1RB0LA_0LC0RG_1LD1RD_0RE0LC_1LC0RF_1LA1RF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LG_1RD1LD_0LE0RC_1RC0LF_1RA1LF_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_093_01 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA0RE_1LA1LF_1RF0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA0LE_1RA1RF_1LF0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_093_02 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RD_1LA1RE_1LB0RF_0RG0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LD_1RA1LE_1RB0LF_0LG0RF_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_093_03 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_0RD1LE_1LA1RF_1LB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_0LD1RE_1RA1LF_1RB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_093_04 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RA_---1RF_0LG0RD_1LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LA_---1LF_0RG0LD_1RB1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_093_05 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1RA_1RF0LC_0LD0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1LA_1LF0RC_0RD0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_093_06 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RB_1RB1RF_1LE0RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LB_1LB1LF_1RE0LG_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_093_07 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RE_1LA0RA_---0LB_1RG1RB_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LE_1RA0LA_---0RB_1LG1LB_1RB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_093_08 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_0LF0RC_1RB1RG_1RF1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_0RF0LC_1LB1LG_1LF1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_093_09 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1LF1RG_1RB1RF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1RF1LG_1LB1LF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_093_10 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_1RG1RE_1RF0RC_1RB1RF_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_1LG1LE_1LF0LC_1LB1LF_1RB1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_093_11 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LF1LA_---1RE_0RC0RE_1RF1LG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1RF1RA_---1LE_0LC0LE_1LF1RG_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_093_12 : ~halts (TM_from_str "1RB0LA_1LC1LD_0LA1LA_1LG1RE_---0RF_0RG1RD_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RD_0RA1RA_1RG1LE_---0LF_0LG1LD_0LC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_093_13 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1RC_1LE0LD_0RF0RA_0RG1RE_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1RD1LC_1RE0RD_0LF0LA_0LG1LE_1RB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_093_14 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LA1LD_1LE---_1LF0LE_1RG1LE_1RB0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_093_15 : ~halts (TM_from_str "1RB0LB_0LC1LB_1LF1RD_0RE0RD_1LA1RE_1RG---_1RD1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_093_16 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RD0LD_0LE---_1RF1LE_0RG0RF_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_093_17 : ~halts (TM_from_str "1RB0LB_1LC1LE_---0LD_0LE0LA_1RF1LG_1RA0RF_1LE1RA") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_093_18 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD1RA_1LE0LD_0LF0LF_1LA0LB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD1LA_1RE0RD_0RF0RF_1RA0RB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_093_19 : ~halts (TM_from_str "1RB0LB_1RC1RF_0LD0RE_1LB1RE_1RD---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LF_0RD0LE_1RB1LE_1LD---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_093_20 : ~halts (TM_from_str "1RB0LC_0RC---_0LD1RC_1RE1LD_0LF0RE_0RB1LG_0LA0LB") c0.
Proof. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_093_21 : ~halts (TM_from_str "1RB0LC_0RC---_0RD1RD_1LE0RD_0LA0LF_1LG1RA_1LB1LF") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_093_22 : ~halts (TM_from_str "1RB0LC_1LA0LF_0LD0RG_1RE---_1LF1RG_0LB1RA_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RF_0RD0LG_1LE---_1RF1LG_0RB1LA_0LE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G B A [0] [1] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_093_23 : ~halts (TM_from_str "1RB0LC_1LA1RA_0RD0LA_1RE0RF_0LB1RC_1LA1RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LA_0LD0RA_1LE0LF_0RB1LC_1RA1LG_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A C A [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_093_24 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LA1LD_1LA0RE_1RD1RF_1RD1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_0RA1RD_1RA0LE_1LD1LF_1LD1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
