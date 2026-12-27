(* BEC7_517.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 517) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_517_00 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RC_1LE0RG_1LF1LC_1RC0LF_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0LD1LC_1RE0LG_1RF1RC_1LC0RF_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_517_01 : ~halts (TM_from_str "1RB---_1RC0LF_1RD0RG_1RE1RD_1LB0RD_0LB1LE_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1LD0LG_1LE1LD_1RB0LD_0RB1RE_1LA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_517_02 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RB_1LE1RD_0LF0LE_1RC0LG_0RA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LB_1RE1LD_0RF0RE_1LC0RG_0LA1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_517_03 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0RF_0LF1RB_1RF0RA_1LG1RE_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LE_1RD0LF_0RF1LB_1LF0LA_1RG1LE_0LD0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E G G [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=10 *)
Lemma bec7_517_04 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1RB_0LE0RB_1LF1RA_1LG0LF_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_0LD1LB_0RE0LB_1RF1LA_1RG0RF_0LE0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F [1;1] [0;0] [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_517_05 : ~halts (TM_from_str "1RB---_1RC1LB_0LD0RC_0RB1LE_0LF1RE_1LA0LG_1LF1LC") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_517_06 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_0RF0LE_0LD1RD_1LC0RG_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LB_0LF0RE_0RD1LD_1RC0LG_0RE0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_517_07 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_0RF0LE_0LD1RD_1LC0RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LB_0LF0RE_0RD1LD_1RC0LG_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_517_08 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0LE0LE_0LF1LC_1LA0LE_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0RE0RE_0RF1RC_1RA0RE_1LC1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_517_09 : ~halts (TM_from_str "1RB0LA_0LC---_1RE0LD_1LC0RC_0RE0RF_1RG1RB_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC---_1LE0RD_1RC0LC_0LE0LF_1LG1LB_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_517_10 : ~halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_1RE0RG_1LF1LB_1LA1RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LC_1LD1RA_1LE0LG_1RF1RB_1RA1LF_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F A A [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_517_11 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RD_1LA0LE_1RF0RA_1RG---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LD_1RA0RE_1LF0LA_1LG---_0RC0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_517_12 : ~halts (TM_from_str "1RB0LA_0RC1RE_0LD0RD_1LA1LD_1RB0RF_0RG---_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC1LE_0RD0LD_1RA1RD_1LB0LF_0LG---_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B A A (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_517_13 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LD1LA_1RF1RE_0RC0RE_1RG---_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_0RD1RA_1LF1LE_0LC0LE_1LG---_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_517_14 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LG1LA_---1RE_1RF0RE_1RC0RD_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LD_1RG1RA_---1LE_1LF0LE_1LC0LD_1RA1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G A A (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_517_15 : ~halts (TM_from_str "1RB0LA_1LC1RB_1LD0LC_0RE0RA_0RF1RE_1RB0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LB_1RD0RC_0LE0LA_0LF1LE_1LB0LG_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=1 *)
Lemma bec7_517_16 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LD1RC_0RB0LD_0LC0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1LE_1RD1LC_0LB0RD_0RC0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_517_17 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RD0LD_1LE---_1RF0LE_0RF0RG_1LA1RG") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_517_18 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LD0RC_0LE1LD_1RF1LG_1RC1RB_---0LF") c0.
Proof. solve_bec7_vm 500%N 4%nat D C C [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_517_19 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD0RC_0LD1LA_1RE1LF_1LB1RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0LE_1RD0LC_0RD1RA_1LE1RF_1RB1LG_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_517_20 : ~halts (TM_from_str "1RB0LB_1RC1RE_1RD---_0RE0RA_1LF0RD_0LG1LA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LE_1LD---_0LE0LA_1RF0LD_0RG1RA_0RF0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_517_21 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD1LG_1RB0RD_1RF0RA_1RG---_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_517_22 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RE0LD_0LC1LB_1RA1RF_1LB1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LA_0LE0RD_0RC1RB_1LA1LF_1RB1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_517_23 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LF1LD_1RB0LG_0RB1LA_0LA---_1LD1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_517_24 : ~halts (TM_from_str "1RB0LC_1LC1RC_0LA1LD_1LA0RE_1RD1RF_1RD1RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC1LC_0RA1RD_1RA0LE_1LD1LF_1LD1LG_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
