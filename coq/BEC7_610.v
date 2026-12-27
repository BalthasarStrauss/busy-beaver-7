(* BEC7_610.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 610) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_610_00 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RC_0LD1LA_0RF1RG_---1RG_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LC_0RD1RA_0LF1LG_---1LG_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_610_01 : ~halts (TM_from_str "1RB1RC_1LA---_1RF0LD_0LC1LE_1LC0RG_0LF1RA_1RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA---_1LF0RD_0RC1RE_1RC0LG_0RF1LA_1LE1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_610_02 : ~halts (TM_from_str "1RB1RC_1LA1RG_0RD1RC_1LE1RD_0LF0LE_1RB1LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LG_0LD1LC_1RE1LD_0RF0RE_1LB1RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_610_03 : ~halts (TM_from_str "1RB1RD_0LB1LC_1RA0RG_0RE1RG_1RF---_0LD1RE_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RB1RC_1LA0LG_0LE1LG_1LF---_0RD1LE_1RB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G B B (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_610_04 : ~halts (TM_from_str "1RB1RD_1RC---_0RD1LF_1LE0RA_1LF1RE_0LG0LF_0RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_0LD1RF_1RE0LA_1RF1LE_0RG0RF_0LB0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_610_05 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0RC_0LE1RA_0LA1LF_1LD1LG_0LA1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_610_06 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LA0RF_1LA1LD_1LB1LE_0RG1RB_---0RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_610_07 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LD_0LG0LF_---1LD_1RG1LB") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_610_08 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE0LG_1LB0LF_---1LD_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_610_09 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RC_1LE1LF_1LG0LD_1LE0LF_1LB---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_610_10 : ~halts (TM_from_str "1RB1RE_0LC---_0LE1LD_1LE0RG_0RF0LC_1RG0RA_1RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_0RE1RD_1RE0LG_0LF0RC_1LG0LA_1LD1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_610_11 : ~halts (TM_from_str "1RB1RE_0LC0RB_1RA1LD_0LE1LD_1RA0LF_---1LG_1LE0LE") c0.
Proof. solve_bec7_vm 500%N 3%nat D B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_610_12 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD1RG_1RE0RE_1LF0RE_0LF1LA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD1LG_1LE0LE_1RF0LE_0RF1RA_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_610_13 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_0RE0RG_1LF0RE_0LF0LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_0LE0LG_1RF0LE_0RF0RA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_610_14 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RG_1LA---_1LF0RE_0LF0LA_0LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LG_1RA---_1RF0LE_0RF0RA_0RF1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_610_15 : ~halts (TM_from_str "1RB1RE_0RC1RG_0LD---_0LA1RD_1LF0RE_0LF1LA_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC1LG_0RD---_0RA1LD_1RF0LE_0RF1RA_0LD0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_610_16 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LD1LC_1RA1LE_1LF0LA_0LA0LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_610_17 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD1RC_1LE0LD_0RA0RG_1RA---_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LF_1RD1LC_1RE0RD_0LA0LG_1LA---_0LA0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_610_18 : ~halts (TM_from_str "1RB1RE_1RC---_1RD1RD_0RE0RA_0RF0LC_1LG0RE_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD1LD_0LE0LA_0LF0RC_1RG0LE_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_610_19 : ~halts (TM_from_str "1RB1RE_1RC1RF_0RD0RB_0LD0LA_1LD0RE_1RG1RF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LF_0LD0LB_0RD0RA_1RD0LE_1LG1LF_1RE---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_610_20 : ~halts (TM_from_str "1RB1RE_1RC1RG_1RD0LB_1LA1RD_1LF0RE_0LF0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1LG_1LD0RB_1RA1LD_1RF0LE_0RF0RA_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_610_21 : ~halts (TM_from_str "1RB1RF_0LC1RG_1RA0RD_1LE1RD_1LC0LE_1LA0RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LG_1LA0LD_1RE1LD_1RC0RE_1RA0LB_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_610_22 : ~halts (TM_from_str "1RB1RF_0RC---_0RD0LC_1LE1LF_1LC1RE_1RG0RF_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_0LD0RC_1RE1RF_1RC1LE_1LG0LF_1RE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_610_23 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB1RD_---0RF_1RG0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB1LD_---0LF_1LG0LA_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_610_24 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1RE0RG_0LE0LA_1LE0RF_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1LE0LG_0RE0RA_1RE0LF_---1RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
