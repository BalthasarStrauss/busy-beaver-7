(* BEC7_846.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 846) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_846_00 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1LF_1RB0RD_1RF0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1RF_1LB0LD_1LF0LG_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_846_01 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA0LE_---1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1LE_1RA0RE_---1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_846_02 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD0RE_1LA1LD_1LF---_1RB0RG_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LF_0RD0LE_1RA1RD_1RF---_1LB0LG_1LE0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_846_03 : ~halts (TM_from_str "1RB0LA_1LB1LC_0RD1RG_1RF1RE_---0RC_0LG0RD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB1RC_0LD1LG_1LF1LE_---0LC_0RG0LD_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_846_04 : ~halts (TM_from_str "1RB0LA_1LC0RB_0LE0LD_1LA1RE_1RD0RF_0RD0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LB_0RE0RD_1RA1LE_1LD0LF_0LD0LG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_846_05 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LD1LA_1RF1RE_0RC0RG_1LA1RF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1RD1RA_1LF1LE_0LC0LG_1RA1LF_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_846_06 : ~halts (TM_from_str "1RB0LA_1RC0RC_1LD0RG_1RF1LE_0RC0LD_0RG---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LC_1RD0LG_1LF1RE_0LC0RD_0LG---_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=1 d1=11 *)
Lemma bec7_846_07 : ~halts (TM_from_str "1RB0LA_1RC0RC_1LD1LE_1RG1LA_1RE0RF_---0RD_1RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LC_1RD1RE_1LG1RA_1LE0LF_---0LD_1LC1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat G A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_846_08 : ~halts (TM_from_str "1RB0LA_1RC1RG_1RD0RA_1LE0RD_0LE0LF_1RB1LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LG_1LD0LA_1RE0LD_0RE0RF_1LB1RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_846_09 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RE1LD_1LC0LG_0RF0RE_1LA1RF_1LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_846_10 : ~halts (TM_from_str "1RB0LB_1LC1LF_1RD0LB_1LA0RE_0RD1RC_1LC1LG_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_846_11 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD0RA_1LE1RD_0RF0LE_0LD1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD0LA_1RE1LD_0LF0RE_0RD1RB_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_846_12 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD1LG_1LA0LE_---0RF_0RF0RC_1RF0LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_846_13 : ~halts (TM_from_str "1RB0LB_1RC1LG_0LD0RC_1RA1LE_---1LF_0LC1LC_1LB1RA") c0.
Proof. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_846_14 : ~halts (TM_from_str "1RB0LC_0LA1RE_0LD1LF_1LA1LD_1LA0RE_1LD1LG_---0LC") c0.
Proof. solve_bec7_vm 500%N 4%nat D E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_846_15 : ~halts (TM_from_str "1RB0LC_1LC1LB_1RD0LB_1LF0RE_0RD1RE_1LA1LG_1RE---") c0.
Proof. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_846_16 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LE1LD_1LE0LG_1LA1LE_1LA0RF_---1RF") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_846_17 : ~halts (TM_from_str "1RB0LC_1RC1RE_0LA1LD_1LA0RE_1RD1RF_1RD1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LE_0RA1RD_1RA0LE_1LD1LF_1LD1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_846_18 : ~halts (TM_from_str "1RB0LD_0LC1RA_0RC1LA_1RG0LE_0LF1LD_1RD---_1RC0LG") c0.
Proof. solve_bec7_vm 1000%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=011 *)
Lemma bec7_846_19 : ~halts (TM_from_str "1RB0LD_1RC0LA_0LA0RF_1LE1RD_0LA1LA_0RG---_1RC0RC") c0.
Proof. solve_bec7_vm 1000%N 3%nat D F G [0] [0] [0;1;1] [0;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_846_20 : ~halts (TM_from_str "1RB0LD_1RC0LC_1RD1LF_1RE1LG_0LB0RE_---0LG_1LD0LA") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_846_21 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LD0LF_1RA1LE_---1LA_1RG1LF_0RC0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_846_22 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RB_0LA1LE_1LA0RB_1RC1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0LB_0RA1RE_1RA0LB_1LC1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_846_23 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RB_1RB0LE_1LG1LC_1RC1RD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD0LB_1LB0RE_1RG1RC_1LC1LD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_846_24 : ~halts (TM_from_str "1RB0LE_0LC0RB_1RD1LA_1RB1LD_1LC0LF_0LG1LE_0RC---") c0.
Proof. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
