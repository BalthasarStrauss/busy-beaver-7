(* BEC7_040.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 40) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_040_00 : ~halts (TM_from_str "1RB---_1LC1RB_0RD0LC_1LB1RE_0RF0LD_1RA0RG_1LG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0LD0RC_1RB1LE_0LF0RD_1LA0LG_1RG1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_040_01 : ~halts (TM_from_str "1RB---_1LC1RD_0RF1RD_1LE0RD_0LE0LB_1RG1RC_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_0LF1LD_1RE0LD_0RE0RB_1LG1LC_1LA0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_040_02 : ~halts (TM_from_str "1RB---_1RC0LC_0RD1RC_1LE0RG_1LF---_1RC0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_0LD1LC_1RE0LG_1RF---_1LC0RF_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_040_03 : ~halts (TM_from_str "1RB---_1RC0RA_1LC1RD_0RB1LE_1LF1RE_1LG0LF_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RC1LD_0LB1RE_1RF1LE_1RG0RF_0LC0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_040_04 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LF_0RF0LE_1RD0LE_1LG1RA_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RF_0LF0RE_1LD0RE_1RG1LA_0RG1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_040_05 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1LF_0LF1RB_1RF0RA_1LG1RE_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_1RD1RF_0RF1LB_1LF0LA_1RG1LE_0LD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_040_06 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0LG_0LB1LE_0LA1LF_0RC0RF_1RF1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=10 d1=01 *)
Lemma bec7_040_07 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0LA_0LE0RC_1LE1LF_0LB0LF_0LB1LF") c0.
Proof. solve_bec7_vm 500%N 0%nat G D D [1;0] [0;0] [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_040_08 : ~halts (TM_from_str "1RB---_1RC1RB_1LD1RF_0RA1LE_0RF0LE_0LG0RG_0LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD1LF_0LA1RE_0LF0RE_0RG0LG_0RD1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_040_09 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RB_1LF0LE_0LD1LC_0LG1RA_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LB_1RF0RE_0RD1RC_0RG1LA_0LG1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=10 d1=10 *)
Lemma bec7_040_10 : ~halts (TM_from_str "1RB---_1RC1RG_0LD1RF_0RA1LE_0LF0LE_0RG1RC_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_0RD1LF_0LA1RE_0RF0RE_0LG1LC_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E F [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_040_11 : ~halts (TM_from_str "1RB0LA_0LC---_0RD1LD_1RE0RG_1RF1RC_1LA1RF_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_0LD1RD_1LE0LG_1LF1LC_1RA1LF_0LB0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_040_12 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RE_1LA1RD_1LF0RE_1RB---_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LE_1RA1LD_1RF0LE_1LB---_1RC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_040_13 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0LE_1LA1RG_0RF0RA_1RD---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0RE_1RA1LG_0LF0LA_1LD---_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_040_14 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RF_0RE0RA_1LA1LE_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LF_0LE0LA_1RA1RE_---1LG_1LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_040_15 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA1LB_1RB0RF_1LG0RG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA1RB_1LB0LF_1RG0LG_1RB---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_040_16 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE1LE_1RF0RG_1LA1RF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE1RE_1LF0LG_1RA1LF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_040_17 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1LF0RG_1RB1RF_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1RF0LG_1LB1LF_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_040_18 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RF0LD_0RE0LC_1LA1RE_1RC0RG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LE_0LF0RD_0LE0RC_1RA1LE_1LC0LG_---1RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=11 d1=10 *)
Lemma bec7_040_19 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0RG_0LE0RF_1LA---_1LF0RG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_0LD0LG_0RE0LF_1RA---_1RF0LG_0RA0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C A A [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=11 *)
Lemma bec7_040_20 : ~halts (TM_from_str "1RB0LB_0RC0RC_1LD0RE_0LA0LD_0RF1RF_0RG1RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0LC_1RD0LE_0RA0RD_0LF1LF_0LG1LE_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_040_21 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LE1LD_0RA1LC_1RA1LF_---1LG_1RC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_040_22 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD0RD_1RE1RD_0RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RB_1RD0LD_1LE1LD_0LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_040_23 : ~halts (TM_from_str "1RB0LC_1LA0LE_1RD1LG_1LB0LE_1RF1LE_0RD0RF_---1LC") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_040_24 : ~halts (TM_from_str "1RB0LC_1LA1LG_0LD1LC_0RE---_1RF0LG_0RF0RB_0LE1LA") c0.
Proof. solve_bec7_vm 500%N 2%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.
