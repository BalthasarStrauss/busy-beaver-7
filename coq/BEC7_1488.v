(* BEC7_1488.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1488) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1488_00 : ~halts (TM_from_str "1RB1RF_0LC---_1RA0RD_1LE1RD_1LC0LE_0RG0RG_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_1LA0LD_1RE1LD_1RC0RE_0LG0LG_0RC1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1488_01 : ~halts (TM_from_str "1RB1RF_0RC---_0LD1RC_1RE1RG_1LA1RB_0LF1LD_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_0RD1LC_1LE1LG_1RA1LB_0RF1RD_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=1 *)
Lemma bec7_1488_02 : ~halts (TM_from_str "1RB1RF_0RC---_0RD0LC_1LE1LF_1LC1RE_1RG0RF_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_0LD0RC_1RE1RF_1RC1LE_1LG0LF_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1488_03 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB1RD_---0RF_1RC0RG_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB1LD_---0LF_1LC0LG_0LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1488_04 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD0RA_1LB0RF_0LB1RG_1RD1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD0LA_1RB0LF_0RB1LG_1LD1RG_0LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat F E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1488_05 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LD0RE_1LB---_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RD_1RD0LE_1RB---_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1488_06 : ~halts (TM_from_str "1RB1RF_0RC1RC_1RD1LA_1LE1RD_0LE0LA_0RG---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LC_1LD1RA_1RE1LD_0RE0RA_0LG---_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1488_07 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RC_1RE1LC_0LD---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1LD_1RA1LC_1LE1RC_0RD---_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1488_08 : ~halts (TM_from_str "1RB1RF_1LC---_0LC0LD_1RE1LD_1RA0RF_1RG1RA_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_0RC0RD_1LE1RD_1LA0LF_1LG1LA_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1488_09 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RD1LB_1LE0RD_1RA0RG_0LF1RE_---0LE") c0.
Proof. solve_bec7_vm 500%N 0%nat B D D (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1488_10 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LC0LD_1RE1LD_0LF1RG_---1RA_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0RC0RD_1LE1RD_0RF1LG_---1LA_0LA0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1488_11 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LD1LC_1RA1LE_1LD1LF_1RC0LG_---1RC") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1488_12 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RD0LC_0LE0RF_0RC1LD_0RA1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1LB_1LD0RC_0RE0LF_0LC1RD_0LA1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1488_13 : ~halts (TM_from_str "1RB1RF_1RC---_1LD0RD_---1RE_0RF1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1RD0LD_---1LE_0LF1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1488_14 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0RE_1LC0LE_1LA1RE_1LG0RF_0LG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_1LD0LE_1RC0RE_1RA1LE_1RG0LF_0RG0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1488_15 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD0RB_0RA0LE_0LD1LC_1LE1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD0LB_0LA0RE_0RD1RC_1RE1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E C [1] [1] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1488_16 : ~halts (TM_from_str "1RB1RF_1RC0RC_0LD0RD_1RA1LE_1RC0LE_1RG0RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LC_0RD0LD_1LA1RE_1LC0RE_1LG0LC_1RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1488_17 : ~halts (TM_from_str "1RB1RF_1RC1RA_0LD0RD_0RB1RE_0LF0LE_0RG1LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LA_0RD0LD_0LB1LE_0RF0RE_0LG1RE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1488_18 : ~halts (TM_from_str "1RB1RF_1RC1RB_1LD0RB_0RA0LE_0LD1LC_1LE1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LB_1RD0LB_0LA0RE_0RD1RC_1RE1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1488_19 : ~halts (TM_from_str "1RB1RG_0LC---_0RD1RC_1LE1RD_0LF0LE_1RA1LF_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0LD1LC_1RE1LD_0RF0RE_1LA1RF_1LE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=10 *)
Lemma bec7_1488_20 : ~halts (TM_from_str "1RB1RG_0LC---_1LE1LD_1LC0LD_0RF0RG_1LC1RG_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1RE1RD_1RC0RD_0LF0LG_1RC1LG_1LA1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1488_21 : ~halts (TM_from_str "1RB1RG_0LC---_1RE0LD_0LC1LD_0RF1RA_1LC0RG_1RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1LE0RD_0RC1RD_0LF1LA_1RC0LG_1LF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1488_22 : ~halts (TM_from_str "1RB1RG_0LC0LD_0LD1LB_0LE1LC_1RF1LE_0RG0RF_0RA---") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1488_23 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0LC_1RE1LC_1RF0RE_1LG1RA_0LE0LA") c0.
Proof. solve_bec7_vm 1000%N 3%nat C E F [0] [1] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1488_24 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD---_1RE1LG_1LB0RD_0LB1LF_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD---_1LE1RG_1RB0LD_0RB1RF_0LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F B [0] [0] [0;1] [0;1] 5000%N. Qed.
