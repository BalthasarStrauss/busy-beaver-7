(* BEC7_591.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 591) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_591_00 : ~halts (TM_from_str "1RB1LD_0RC1LE_1RD---_1LB1RF_0LB1RA_1LG0RF_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1RE_1LD---_1RB1LF_0RB1LA_1RG0LF_0RG0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_591_01 : ~halts (TM_from_str "1RB1LD_1LC0LB_0RE1RA_1LB1RD_0RF1RE_0RG---_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0RB_0LE1LA_1RB1LD_0LF1LE_0LG---_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_591_02 : ~halts (TM_from_str "1RB1LD_1LC0RE_0LC1LD_1LA1LF_0RB0RF_1LG1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_0RC1RD_1RA1RF_0LB0LF_1RG1LE_0RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_591_03 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LA1RA_1LF0RE_0RD1RD_0LG1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1RA1LA_1RF0LE_0LD1LD_0RG1RC_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=0001 *)
Lemma bec7_591_04 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LA0LD_1LB---_0LG1LF_1RB0RF_0LB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;0;0;1] [1;1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=01 *)
Lemma bec7_591_05 : ~halts (TM_from_str "1RB1LD_1RC0LE_0LA0RF_1LG1LE_1LB1RE_0RC0RA_0LA---") c0.
Proof. solve_bec7_vm 500%N 4%nat E F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_591_06 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RG_1LE1LC_1LB0LF_0RD---_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_591_07 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LD0RG_---1LE_1LA1LE_1LB1LF_0RC1RB") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_591_08 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_1RF0RE_1RG0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_1LF0LE_1LG0LA_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B D D (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_591_09 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA0RB_1LG1LE_0LF1LD_1RB0RD_0LC---") c0.
Proof. solve_bec7_vm 500%N 4%nat E C C (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=10 d1=01 *)
Lemma bec7_591_10 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LA0RC_---1LE_0LF1LF_1LG0LB_1LB1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C [1;0] [1;1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_591_11 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RF_1LB1LA_1LA0LE_0LA0RG_---0RF") c0.
Proof. solve_bec7_vm 500%N 4%nat D F F (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_591_12 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LA0RC_1LF1LE_0LB---_1LB0LA_0LG1LD") c0.
Proof. solve_bec7_vm 500%N 3%nat F C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_591_13 : ~halts (TM_from_str "1RB1LD_1RC1LA_1RD---_1LE0LD_1RF1LD_0RG0RF_0LE1RA") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_591_14 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_---0LE_1LA0LF_1LE0LG_0RE1RF") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_591_15 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_0LF0LE_1LF1RD_1LA0LG_---1LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_591_16 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1LG0LE_1RB0LF_0RB1LE_0LF---") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_591_17 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RC_1RE0LD_1RF0RG_0LG1RE_---1LA") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_591_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_0RD0RC_1RE0LG_1LA1RF_---1RE_0LB1LG") c0.
Proof. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_591_19 : ~halts (TM_from_str "1RB1LD_1RC1LG_0RD1RF_0LE0RC_1LA---_0LF0LA_0LB1LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G D D (@nil Sym) (@nil Sym) [0;1] [1;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_591_20 : ~halts (TM_from_str "1RB1LE_0LC0LG_1LD1LB_1RA---_1RF1LE_1RB0RF_0LC0RD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_591_21 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LD0LC_1RE0RF_0LF0RE_1LA1LG_1LC---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_591_22 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LG_1RE0LE_1LA0LF_1LA1LC_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E B B [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_591_23 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RC_0LE1LD_1LA1LF_1LC1LG_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E B B (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_591_24 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD1RB_1LE1RD_0LF0LE_0RA1LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD1LB_1RE1LD_0RF0RE_0LA1RF_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.
