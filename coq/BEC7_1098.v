(* BEC7_1098.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1098) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1098_00 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_1LE0LD_0LF0RD_0RG0RB_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_1RE0RD_0RF0LD_0LG0LB_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1098_01 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LF_1LF0LE_1LG0LD_0RB1RA_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RF_1RF0RE_1RG0RD_0LB1LA_0LF0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E G [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1098_02 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RB_1LE0LD_1RF0LD_0RB1LB_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LB_1RE0RD_1LF0RD_0LB1RB_1LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1098_03 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RA1LE_1LA0LF_0LG1RF_1RC0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1098_04 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LE0LB_0LF0LG_1RF0LG_1LA1RD") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_1098_05 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1LF_0LB1RE_0LA1LE_1RG0LF_0RG0RC") c0.
Proof. solve_bec7_vm 1000%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1098_06 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RC_1LA1RB_1LB0RF_0LB0LG_1LF1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=10 *)
Lemma bec7_1098_07 : ~halts (TM_from_str "1RB---_1RC1RA_0LD1LF_0RA1LE_0LD0LE_0RG1RF_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LA_0RD1RF_0LA1RE_0RD0RE_0LG1LF_0RD0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1098_08 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1RB0LE_0LF0RE_1LC0LE_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_1LB0RE_0RF0LE_1RC0RE_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1098_09 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1RF0LE_0LD1LC_0LA1LF_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_1LF0RE_0RD1RC_0RA1RF_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1098_10 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RE_1LA1RD_---0RF_1LA0RE_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LE_1RA1LD_---0LF_1RA0LE_1RC1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1098_11 : ~halts (TM_from_str "1RB0LA_0RC1LF_1LD1LE_1LA1RD_1LC0RG_1RE1RC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1RF_1RD1RE_1RA1LD_1RC0LG_1LE1LC_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1098_12 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA0RD_0RG1RF_0LD0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA0LD_0LG1LF_0RD0RC_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1098_13 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD1RE_1LA1LF_---0RD_1RF0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD1LE_1RA1RF_---0LD_1LF0LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1098_14 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA0RD_1RB0RF_1RG---_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA0LD_1LB0LF_1LG---_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1098_15 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD0RE_1LA0LD_1RF---_1LD0RG_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LG_0RD0LE_1RA0RD_1LF---_1RD0LG_0LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1098_16 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LD1LC_1LA1RE_1RD0RF_1RE0RG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RE_1RD1RC_1RA1LE_1LD0LF_1LE0LG_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1098_17 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RE0LD_1LA1RG_1RG0RF_0RC0RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0RE_1LE0RD_1RA1LG_1LG0LF_0LC0LF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1098_18 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0RD_0LF---_1LA1RG_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE0LD_0RF---_1RA1LG_1LF0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1098_19 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RE0LD_1RF0LF_1RG0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LE0RD_1LF0RF_1LG0LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1098_20 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_0RF1RE_1LF0RC_0RC1RG_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_---1RA_0LF1LE_1RF0LC_0LC1LG_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1098_21 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RE1LA_0RB0LD_---1RF_1LG0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0LE1RA_0LB0RD_---1LF_1RG0LC_1LB1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G A A (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1098_22 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LA0LD_1RE---_1LF0LE_1RG1LE_1RB0RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1098_23 : ~halts (TM_from_str "1RB0LB_1LC1LD_---1LA_0LE1LD_1RF0LE_0RF1RG_1LC1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1098_24 : ~halts (TM_from_str "1RB0LB_1LC1RG_0RD0LC_1RE0RF_1LA1RC_1LA---_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LG_0LD0RC_1LE0LF_1RA1LC_1RA---_1LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.
