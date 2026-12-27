(* BEC7_1559.v — 13 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1559) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=11 *)
Lemma bec7_1559_00 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD1RD_1LB1LE_0RF1RE_1LD0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD1LD_1RB1RE_0LF1LE_1RD0LA_0RF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1559_01 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD1RE_1LB1LE_0RF1RE_1LD0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD1LE_1RB1RE_0LF1LE_1RD0LA_1LF---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat E B B [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1559_02 : ~halts (TM_from_str "1RB1RG_0RC0RG_0LD---_1LE0RD_0LE0LF_1RA1RD_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LG_0RD---_1RE0LD_0RE0RF_1LA1LD_1RF1LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1559_03 : ~halts (TM_from_str "1RB1RG_0RC1RD_0LC1LA_0RE---_1LE1RF_0LA1RF_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LD_0RC1RA_0LE---_1RE1LF_0RA1LF_1RC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1559_04 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1RC_0RE0LD_1LC1RF_0LD0RG_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1RD1LC_0LE0RD_1RC1LF_0RD0LG_1LE0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1559_05 : ~halts (TM_from_str "1RB1RG_1LC---_1LE0RD_1RC1RD_1RA0LF_0LE1LC_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1RE0LD_1LC1LD_1LA0RF_0RE1RC_0RD1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat D F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=0 d1=01 *)
Lemma bec7_1559_06 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RA0LD_0LE0LA_0RF0LD_0RB---_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LA0RD_0RE0RA_0LF0RD_0LB---_1LB0LF")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat A D E [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1559_07 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LC0LD_1RE0LF_0LF1RF_0RA1LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LB_0RC0RD_1LE0RF_0RF1LF_0LA1RD_1LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1559_08 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0LC_1RE0RB_0RF0RB_1LD1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_0RD0RC_1LE0LB_0LF0LB_1RD1LF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1559_09 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LD0LC_1RE0RF_0RB0RD_0RA0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LA_1RD0RC_1LE0LF_0LB0LD_0LA0RB_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat A C C (@nil Sym) (@nil Sym) [0;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1559_10 : ~halts (TM_from_str "1RB1RG_1LC1RB_0RD0LC_0LB1RE_0RF---_1RA0RF_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0LD0RC_0RB1LE_0LF---_1LA0LF_0RF0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=4 qL=- d1=11 *)
Lemma bec7_1559_11 : ~halts (TM_from_str "1RB1RG_1RC---_1LC1LD_1RE0LD_0RF1RE_0LB1RA_0RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RC1RD_1LE0RD_0LF1LE_0RB1LA_0LB0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 4%nat E D D (@nil Sym) (@nil Sym) [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_1559_12 : ~halts (TM_from_str "1RB1RG_1RC---_1RD1RC_1LE0RC_1RA0LF_0LE1LD_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1LD1LC_1RE0LC_1LA0RF_0RE1RD_0RF1LE")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
