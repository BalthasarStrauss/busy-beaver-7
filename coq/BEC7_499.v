(* BEC7_499.v — 20 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 499) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=1000 bsz=0 qL=- d1=01 *)
Lemma bec7_499_00 : ~halts (TM_from_str "1RB1RF_1RC---_0RD1RB_1LE0RF_0RA0LG_1RD0LC_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC---_0LD1LB_1RE0LF_0LA0RG_1LD0RC_0RE1RD")). check_mirror_id7_bec. solve_bec7_vm 1000%N 0%nat F G G (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_499_01 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD0RB_0RA0LE_0LD1LC_---1RG_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD0LB_0LA0RE_0RD1RC_---1LG_1RF0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_499_02 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD1RC_1LE0LD_1RF0LG_---0RA_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LD_1RD1LC_1RE0RD_1LF0RG_---0LA_0LA1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_499_03 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD1RC_1LE0LD_1RA0LG_0RA---_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD1LC_1RE0RD_1LA0RG_0LA---_0LE0RD")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_499_04 : ~halts (TM_from_str "1RB1RF_1RC1RB_1LD0RB_0RA0LE_0LD1LC_1LC1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LB_1RD0LB_0LA0RE_0RD1RC_1RC1LG_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_499_05 : ~halts (TM_from_str "1RB1RF_1RC1RC_0RD---_1LE1RD_1RA1LA_1LG0RF_0LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1LC_0LD---_1RE1LD_1LA1RA_1RG0LF_0RG1RA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_499_06 : ~halts (TM_from_str "1RB1RG_0LB1RC_0RD0RF_1LE1RD_0LE1LA_1LE---_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1LC_0LD0LF_1RE1LD_0RE1RA_1RE---_1RE0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_499_07 : ~halts (TM_from_str "1RB1RG_0LC---_0RE0LD_0LC1RC_1LF0RA_1LC0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0LE0RD_0RC1LC_1RF0LA_1RC0LG_1LF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D C [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_499_08 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD---_1LE1LA_1RF0LC_1RG1LF_1RD0RG") c0.
Proof. solve_bec7_vm 500%N 3%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_499_09 : ~halts (TM_from_str "1RB1RG_0RC0RB_1RD0RA_1LE1RD_0LF0LE_1LB1LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LB_1LD0LA_1RE1LD_0RF0RE_1RB1RD_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=1000 bsz=4 qL=- d1=11 *)
Lemma bec7_499_10 : ~halts (TM_from_str "1RB1RG_0RC1RA_0LD---_1LE0LD_1RA1LF_1LD0RE_0RG0RA") c0.
Proof. solve_bec7_vm 1000%N 4%nat D G G (@nil Sym) (@nil Sym) [1;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_499_11 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1RC_0RE0LD_1LC1RF_---0RG_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1RD1LC_0LE0RD_1RC1LF_---0LG_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=01 d1=01 *)
Lemma bec7_499_12 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC---_1LB0RF_1LA1RF_0LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC---_1RB0LF_1RA1LF_0RB0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D [0;1] [0;0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_499_13 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC0LA_0RF---_1RG0RC_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC0RA_0LF---_1LG0LC_1LB0LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_499_14 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LE1LD_1LC0LC_1RF0LE_0RF0RA_---1RD") c0.
Proof. solve_bec7_vm 500%N 2%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_499_15 : ~halts (TM_from_str "1RB1RG_1RC0LA_1LD1LF_1RA0LE_0LC1LB_---1LC_1LD0RG") c0.
Proof. solve_bec7_vm 500%N 4%nat C G G (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_499_16 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD---_1LB1RD_1LF0LD_1RG1LF_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_499_17 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RC_0LD0LE_1RA0LF_1LE1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LC_0RD0RE_1LA0RF_1RE1RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_499_18 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0LD_0LE1LC_1RF0LD_0RF0RB_0LD---") c0.
Proof. solve_bec7_vm 500%N 0%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_499_19 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0RB_1RF0LE_0LD1LC_1RC1RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0LB_1LF0RE_0RD1RC_1LC1LA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
