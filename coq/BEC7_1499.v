(* BEC7_1499.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1499) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=11 d1=11 *)
Lemma bec7_1499_00 : ~halts (TM_from_str "1RB0RF_0LC0LE_0LD1LC_1RE0LC_1RA1LG_1RA0RA_---0RC") c0.
Proof. solve_bec7_vm 1000%N 4%nat C A A [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=4 qL=- d1=10 *)
Lemma bec7_1499_01 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE---_1RB0LE_1RG0RG_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE---_1LB0RE_1LG0LG_1RA1RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1499_02 : ~halts (TM_from_str "1RB0RF_0RC1RA_0LD0RD_1LE1LD_1RB0LE_1RG0RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LA_0RD0LD_1RE1RD_1LB0RE_1LG0LD_1RA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1499_03 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA1RC_0LE---_1LC1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA1LC_0RE---_1RC1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1499_04 : ~halts (TM_from_str "1RB0RF_1LC0LB_1RF1RD_1LA0LE_1LB1RE_1RE0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0RB_1LF1LD_1RA0RE_1RB1LE_1LE0LG_1LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1499_05 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE1LD_0LB0RG_1RF1LE_1RB0RF_1RA---") c0.
Proof. solve_bec7_vm 500%N 3%nat E F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1499_06 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LC0LD_1RE1RB_1RA1RG_1LD1RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LB_0RC0RD_1LE1LB_1LA1LG_1RD1LF_1RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=00 d1=1 *)
Lemma bec7_1499_07 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LC1LD_1LE0RG_1RA---_0RA0RD_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_0RC1RD_1RE0LG_1LA---_0LA0LD_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat G C C [0;0] [0;0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1499_08 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD1RC_0RB0LD_0LB0LF_1RG1RA_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD1LC_0LB0RD_0RB0RF_1LG1LA_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1499_09 : ~halts (TM_from_str "1RB0RF_1LC1RB_0LD0LC_0RE1RG_1RF1RA_1LD---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LB_0RD0RC_0LE1LG_1LF1LA_1RD---_0RB0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1499_10 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LE0LD_1LE1LF_1RF1LC_0LG0RA_---0LD") c0.
Proof. solve_bec7_vm 500%N 3%nat C A A (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1499_11 : ~halts (TM_from_str "1RB0RF_1RC---_0LC0LD_1RE1LD_1LG1RA_1RD1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_0RC0RD_1LE1RD_1RG1LA_1LD1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1499_12 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RD_1LA1RE_0RC1RE_1LG1RF_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LD_1RA1LE_0LC1LE_1RG1LF_0RA0RG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1499_13 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD0RA_1LE1RD_1LB0LE_0RG0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RF_1RD0LA_1RE1LD_1RB0RE_0LG0RE_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=001 *)
Lemma bec7_1499_14 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RA_1LE0LD_1RB1LB_1RC1LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LA_1RE0RD_1LB1RB_1LC1RG_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;0;1] [1;1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1499_15 : ~halts (TM_from_str "1RB0RG_0LB1RC_0RD---_0LE1RD_1RF0RG_1LA0LF_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1LC_0LD---_0RE1LD_1LF0LG_1RA0RF_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1499_16 : ~halts (TM_from_str "1RB0RG_0LB1RC_1LD1RC_0RE0LD_0LC1RF_1LE0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1LC_1RD1LC_0LE0RD_0RC1LF_1RE0LA_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1499_17 : ~halts (TM_from_str "1RB0RG_0LB1RC_1LD1RC_0RE0LD_1LC1RF_---0RA_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RB1LC_1RD1LC_0LE0RD_1RC1LF_---0LA_1LE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1499_18 : ~halts (TM_from_str "1RB0RG_0LC0LD_1LE1LD_0LB0RF_0LF---_1RG1LF_0RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=10 *)
Lemma bec7_1499_19 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RE1RD_1RC0LD_0LF0LA_0RG1LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LF_1LE1LD_1LC0RD_0RF0RA_0LG1RD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat C D D (@nil Sym) (@nil Sym) [1;0] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1499_20 : ~halts (TM_from_str "1RB0RG_0RC1LA_1RD0RE_1LE1RD_0LF0LE_0RA0LD_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RA_1LD0LE_1RE1LD_0RF0RE_0LA0RD_---1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1499_21 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD1LE_1LE---_1LF1LB_1RA0LE_0RA1RF") c0.
Proof. solve_bec7_vm 500%N 3%nat E G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1499_22 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RD_0RE1RA_1LF1LE_1RB0LF_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LD_0LE1LA_1RF1RE_1LB0RF_---0LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1499_23 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RD_1LE1RA_0RF0LE_0LA---_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LD_1RE1LA_0LF0RE_0RA---_1LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=1 d1=11 *)
Lemma bec7_1499_24 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD1RF_1LE---_1RB0LE_---1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD1LF_1RE---_1LB0RE_---1LA_---0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat B E E [1] [0] [1;1] [1;1] 5000%N. Qed.
