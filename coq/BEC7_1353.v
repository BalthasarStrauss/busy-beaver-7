(* BEC7_1353.v — 13 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1353) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=11 d1=11 *)
Lemma bec7_1353_00 : ~halts (TM_from_str "1RB1RG_0LC1RE_0RD1RC_1LE0RA_1LF1RC_0RB0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LE_0LD1LC_1RE0LA_1RF1LC_0LB0RF_1LD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F [1;1] [0;0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1353_01 : ~halts (TM_from_str "1RB1RG_0LC1RE_1LD1RC_0LD1LA_0RC0RF_1LA---_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LE_1RD1LC_0RD1RA_0LC0LF_1RA---_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1353_02 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD0RE_1LB1RD_1RF0LE_0RG---_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD0LE_1RB1LD_1LF0RE_0LG---_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D B B (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1353_03 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD1RF_0RD1LE_1LB1RE_---0RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD1LF_0LD1RE_1RB1LE_---0LG_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat E B B [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1353_04 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD---_1LE1RD_0RF0LE_1LD1RB_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LG_1RD---_1RE1LD_0LF0RE_1RD1LB_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=1 *)
Lemma bec7_1353_05 : ~halts (TM_from_str "1RB1RG_0RC1LC_1RD0RA_1LE1RD_0LF0LE_0RG0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RC_1LD0LA_1RE1LD_0RF0RE_0LG0RD_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1353_06 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1RF_0LD1LA_0RF1RC_---1RC_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD1LF_0RD1RA_0LF1LC_---1LC_1RD0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=11 *)
Lemma bec7_1353_07 : ~halts (TM_from_str "1RB1RG_1LC0RF_---1LD_1LE0LD_0RF0LC_1LE1RA_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_---1RD_1RE0RD_0LF0RC_1RE1LA_0LB1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1353_08 : ~halts (TM_from_str "1RB1RG_1LC1LB_---1RD_1RF1LE_1LD0LE_1RA0RF_1RD0RA") c0.
Proof. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1353_09 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RD0LC_0LB1RE_1LF0RF_---1RA_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0LD0RC_0RB1LE_1RF0LF_---1LA_1RE0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1353_10 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LD0LC_1RE0LD_0RF1RC_1RF0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1RD0RC_1LE0RD_0LF1LC_1LF0LA_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1353_11 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RF_1LE1RD_0RC0LE_1LE0RG_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LF_1RE1LD_0LC0RE_1RE0LG_1LC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=01 d1=1 *)
Lemma bec7_1353_12 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0RC_0LD0LE_0RA0LF_1LE1LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0LC_0RD0RE_0LA0RF_1RE1RE_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D E [0;1] [0;0] [1] [0] 5000%N. Qed.
