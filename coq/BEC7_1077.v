(* BEC7_1077.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1077) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_1077_00 : ~halts (TM_from_str "1RB1LG_1RC1LB_0LD0RC_0RA1LE_1LA0LF_0LE0LE_---0RE") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1077_01 : ~halts (TM_from_str "1RB1LG_1RC1RC_0LD0RD_0RE1RD_1LF1RE_0LA0LF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LC_0RD0LD_0LE1LD_1RF1LE_0RA0RF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1077_02 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LC1LD_0LG0LE_1RF0LE_0RF0RB_0LA---") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1077_03 : ~halts (TM_from_str "1RB1LG_1RC1RC_1RD0RD_0RE1RD_1LF1RE_0LG0LF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LC_1LD0LD_0LE1LD_1RF1LE_0RG0RF_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1077_04 : ~halts (TM_from_str "1RB1LG_1RC1RC_1RD0RD_1RE1RD_1LF0RE_0LF0LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1LC_1LD0LD_1LE1LD_1RF0LE_0RF0RG_---1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1077_05 : ~halts (TM_from_str "1RB1RA_0LC1LB_1LE1LD_0LB0LC_1LF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1077_06 : ~halts (TM_from_str "1RB1RA_0RC0RA_1RD0LG_1LE1RC_1RB0LF_1LD0LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LA_1LD0RG_1RE1LC_1LB0RF_1RD0RF_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=01 *)
Lemma bec7_1077_07 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0LC_1RE1LC_1RF0RE_1LF0LA_1RF---") c0.
Proof. solve_bec7_vm 500%N 3%nat C E E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1077_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LE0LD_0LC1LB_1RF1RE_1RG1LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1RE0RD_0RC1RB_1LF1LE_1LG1RB_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1077_09 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_0LE0LF_1RE0RA_---0LG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_0RE0RF_1LE0LA_---0RG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1077_10 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RB1RF_0RA1RG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LB1LF_0LA1LG_---0RE")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1077_11 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LC0LD_1RE1LD_1RF0RA_1RG0LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_0RC0RD_1LE1RD_1LF0LA_1LG0RC_---0RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1077_12 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RG1LD_1RB0LD_0RB1RF_1LA0RC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_1LG1RD_1LB0RD_0LB1LF_1RA0LC_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1077_13 : ~halts (TM_from_str "1RB1RA_1LC1RE_1LD1RC_0RB0LD_1LD0RF_1RA0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LE_1RD1LC_0LB0RD_1RD0LF_1LA0LG_---1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1077_14 : ~halts (TM_from_str "1RB1RB_1LC0LD_0LE1LD_1LB0RF_0LF---_1RG0LF_0RG0RA") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1077_15 : ~halts (TM_from_str "1RB1RB_1RC0LF_1RD1RA_1RE0RG_1LB0RD_0LB1LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RF_1LD1LA_1LE0LG_1RB0LD_0RB1RE_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1077_16 : ~halts (TM_from_str "1RB1RC_0LA1RA_1LD---_0LD1LE_1RE1RF_0RA1LG_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LA_1RD---_0RD1RE_1LE1LF_0LA1RG_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1077_17 : ~halts (TM_from_str "1RB1RC_0LA1RE_1RD1RB_1LE0RC_1RG0LF_0LE1LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LE_1LD1LB_1RE0LC_1LG0RF_0RE1RD_---1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1077_18 : ~halts (TM_from_str "1RB1RC_0LA1RG_1RD1RB_1LE0RC_1RC0LF_0LE1LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1LG_1LD1LB_1RE0LC_1LC0RF_0RE1RD_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1077_19 : ~halts (TM_from_str "1RB1RC_0LC0RE_0RC1LD_0LE1LF_1RA0LG_0LC---_1LE0LG") c0.
Proof. solve_bec7_vm 500%N 3%nat G C C (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_1077_20 : ~halts (TM_from_str "1RB1RC_0RC0LG_1RD0RB_1LE1RC_0LF0LE_0RG1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RG_1LD0LB_1RE1LC_0RF0RE_0LG1RD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C E F [0] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1077_21 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RE1RF_1LD1RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LE1LF_1RD1LG_---1RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1077_22 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1LG_---1RG_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1RG_---1LG_0RA1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1077_23 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LD0RC_0LD1LA_0RF1RG_0LA1RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1LE_1RD0LC_0RD1RA_0LF1LG_0RA1LF_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1077_24 : ~halts (TM_from_str "1RB1RC_1LC0RB_0LD1LC_1RA0LE_1LF0RE_1LG---_1LC0LA") c0.
Proof. solve_bec7_vm 500%N 4%nat C B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.
