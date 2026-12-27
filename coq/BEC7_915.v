(* BEC7_915.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 915) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_915_00 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD0RD_1LE1RG_0LF0LE_0RG0LF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD0LD_1RE1LG_0RF0RE_0LG0RF_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_915_01 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD0RD_1LE1RG_0RF0LE_0LB1RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD0LD_1RE1LG_0LF0RE_0RB1LB_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_915_02 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LC1LD_0LE0RE_1RF0LF_0RA---_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_0RC1RD_0RE0LE_1LF0RF_0LA---_0LB1LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_915_03 : ~halts (TM_from_str "1RB0RD_1RC0RE_0RD---_0RE1RD_1LF1RE_0LG0LF_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LE_0LD---_0LE1LD_1RF1LE_0RG0RF_1LA1RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=11 d1=1 *)
Lemma bec7_915_04 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_0LE1LD_1LA0LF_---1LG_0RA0LF") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C [1;1] [0;0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_915_05 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_0LE1LG_1RF0LD_1LA1RB_1LE---") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_915_06 : ~halts (TM_from_str "1RB0RD_1RC1LB_0LA0RC_1LE---_1LF0RF_1LA0LG_1LE1RD") c0.
Proof. solve_bec7_vm 500%N 3%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_915_07 : ~halts (TM_from_str "1RB0RD_1RC1LE_0RD0RC_1LD0LE_1LB1LF_1RA1LG_---1LE") c0.
Proof. solve_bec7_vm 500%N 0%nat E C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=01 *)
Lemma bec7_915_08 : ~halts (TM_from_str "1RB0RE_0LB1RC_1LD1LA_1LA1LC_0RF1RA_1LB0RG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RB1LC_1RD1RA_1RA1RC_0LF1LA_1RB0LG_0LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat G B B (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_915_09 : ~halts (TM_from_str "1RB0RE_0LC0LF_0LD1LC_1RE0LC_1RA0RA_1LC0LG_---0RF") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_915_10 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RC_1RA1RG_1LF0RG_0LF0LD_0RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC---_1RD1LC_1LA1LG_1RF0LG_0RF0RD_0LE1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=1 *)
Lemma bec7_915_11 : ~halts (TM_from_str "1RB0RE_0RC0RD_1LA1RC_1RE1RG_1LF1RE_0LA0LF_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LD_1RA1LC_1LE1LG_1RF1LE_0RA0RF_---1LD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_915_12 : ~halts (TM_from_str "1RB0RE_0RC1RD_1LA1RC_1LA1RG_1LF1RE_0LA0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LD_1RA1LC_1RA1LG_1RF1LE_0RA0RF_---0LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=3 qL=1 d1=01 *)
Lemma bec7_915_13 : ~halts (TM_from_str "1RB0RE_0RC1RE_0LD---_1RE1LF_1LF0RA_1LD0LG_1LD1LC") c0.
Proof. solve_bec7_vm 1000%N 3%nat F A E [1] [0] [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_915_14 : ~halts (TM_from_str "1RB0RE_1LC1LE_1LD1RC_0RB0LD_0RF0RG_0LA1RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_1RD1LC_0LB0RD_0LF0LG_0RA1LA_---1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_915_15 : ~halts (TM_from_str "1RB0RE_1LC1LE_1LD1RC_0RB0LD_0RF1RA_0LB1RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RE_1RD1LC_0LB0RD_0LF1LA_0RB1LG_---0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_915_16 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RD0LC_1LB1RA_1RD0RF_1RG1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_0LD0RC_1RB1LA_1LD0LF_1LG1LE_0RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_915_17 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA1LB_1LF0LG_1RE---_0RF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA1RB_1RF0RG_1LE---_0LF1LD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_915_18 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_0RA1LB_1LF1RG_1RG1RD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_0LA1RB_1RF1LG_1LG1LD_---0RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_915_19 : ~halts (TM_from_str "1RB0RE_1LC1RB_1LD0LC_1RA0RF_1RD---_0RE1LG_1RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LB_1RD0RC_1LA0LF_1LD---_0LE1RG_1LG0RB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=001 *)
Lemma bec7_915_20 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_1RA0LA_1RA0RG_1RA1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RC_1LA0RA_1LA0LG_1LA1RD_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat F C C (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_915_21 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LE0RD_0RB1RD_1RD0LE_---1RG_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LF_1RE0LD_0LB1LD_1LD0RE_---1LG_1LD0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat D E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_915_22 : ~halts (TM_from_str "1RB0RE_1RC---_0LD0LE_1RA1LD_1RF1RE_1LG0RF_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC---_0RD0RE_1LA1RD_1LF1LE_1RG0LF_0RG0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_915_23 : ~halts (TM_from_str "1RB0RE_1RC1RD_0RD1RB_1LA1RG_1LF0RE_0LF0LA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LD_0LD1LB_1RA1LG_1RF0LE_0RF0RA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_915_24 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD0RB_1RB0LE_0LD1LC_0LA1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC1LF_1RD0LB_1LB0RE_0RD1RC_0RA1LG_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.
