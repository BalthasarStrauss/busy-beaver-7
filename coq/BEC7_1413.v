(* BEC7_1413.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1413) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1413_00 : ~halts (TM_from_str "1RB0RF_1LC1RG_0RD0LC_1LB1RE_---0RA_1RD1RA_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_0LD0RC_1RB1LE_---0LA_1LD1LA_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1413_01 : ~halts (TM_from_str "1RB0RF_1RC0RD_1LB0RB_1RE1LA_1RF---_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LD_1RB0LB_1LE1RA_1LF---_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1413_02 : ~halts (TM_from_str "1RB0RF_1RC1RE_1RD0RE_0LC---_1LA1RB_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LE_1LD0LE_0RC---_1RA1LB_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=10 d1=11 *)
Lemma bec7_1413_03 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD1RF_0RA1LE_0LD0LE_0RE0RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD1LF_0LA1RE_0RD0RE_0LE0LA_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E D [1;0] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=2 qL=- d1=01 *)
Lemma bec7_1413_04 : ~halts (TM_from_str "1RB0RG_0LC---_0RD1RD_1LE1RC_0LF0LC_1RG0LE_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_0LD1LD_1RE1LC_0RF0RC_1LG0RE_1LA0LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 2%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1413_05 : ~halts (TM_from_str "1RB0RG_0LC1LA_1LE1RD_1LE0RA_1LF1RE_0RC0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1RA_1RE1LD_1RE0LA_1RF1LE_0LC0RF_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1413_06 : ~halts (TM_from_str "1RB0RG_0RC0RC_1RD0RG_1LE1RD_0LF0LE_0RA1RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LC_1LD0LG_1RE1LD_0RF0RE_0LA1LD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1413_07 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LA1RC_1RE---_0LF1LG_0LA0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0LD_1RA1LC_1LE---_0RF1RG_0RA0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1413_08 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RF_1LE1RB_1RB0LE_1RB1RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LD_1RD1LF_1RE1LB_1LB0RE_1LB1LA_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1413_09 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD0RC_0LD0LE_1LF1LA_0LG---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LG_1RD0LC_0RD0RE_1RF1RA_0RG---_1LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1413_10 : ~halts (TM_from_str "1RB0RG_1LC0LD_0LE1LD_1LB---_1RF0LE_0RF0RA_0LA1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1413_11 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD1RC_0RE0LD_1RF1LG_0LB1RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD1LC_0LE0RD_1LF1RG_0RB1LA_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_1413_12 : ~halts (TM_from_str "1RB0RG_1LC0RG_0LC0LD_0LE0RF_1RF1LC_1RA---_0RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LG_0RC0RD_0RE0LF_1LF1RC_1LA---_0LB0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1413_13 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RE0LD_1RA0LC_0RF1RE_1LA1LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LA_0LE0RD_1LA0RC_0LF1LE_1RA1RC_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1413_14 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_0RE1LB_1RF---_0RA0RF_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_0LE1RB_1LF---_0LA0LF_0LE0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1413_15 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_0LB1RE_1LE1RF_0RA0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_0RB1LE_1RE1LF_0LA0RE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1413_16 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RD0LC_0LE1RF_1LC0RA_1LF1RE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_0LD0RC_0RE1LF_1RC0LA_1RF1LE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1413_17 : ~halts (TM_from_str "1RB0RG_1LC1RB_1LD0LC_0RD1LE_0RE1RF_0RA1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LB_1RD0RC_0LD1RE_0LE1LF_0LA1RC_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1413_18 : ~halts (TM_from_str "1RB0RG_1LC1RD_1LA0LC_0RE1RF_---1RF_0LA1RD_1LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LD_1RA0RC_0LE1LF_---1LF_0RA1LD_1RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_1413_19 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RD0LC_1LB0LE_1RF0LA_1RA---_0RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC1LE_0LD0RC_1RB0RE_1LF0RA_1LA---_0LB0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1413_20 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1LA_1LE1RD_0RC0LE_---1RA_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1RA_1RE1LD_0LC0RE_---1LA_1LA0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1413_21 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1RC_0RE0LD_1LC1LA_1LF1RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1LC_0LE0RD_1RC1RA_1RF1LA_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=10 *)
Lemma bec7_1413_22 : ~halts (TM_from_str "1RB0RG_1RC1RA_0LD---_1LG1LE_1LF0LE_1LD0RB_1RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LA_0RD---_1RG1RE_1RF0RE_1RD0LB_1LF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=01 *)
Lemma bec7_1413_23 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD1RB_0LE0LD_1RF1LD_0RA0RE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD1LB_0RE0RD_1LF1RD_0LA0LE_1LE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B D D [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1413_24 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD0RG_0RE0LB_1LF0RE_0LF0RB_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD0LG_0LE0RB_1RF0LE_0RF0LB_---1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
