(* BEC7_1330.v — 6 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1330) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1330_00 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RF0RD_1LE1RD_0LC0LE_0RB1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1LF0LD_1RE1LD_0RC0RE_0LB1LA_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1330_01 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RF0RD_1LE1RD_0LC0LE_1RA0LB_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1LF0LD_1RE1LD_0RC0RE_1LA0RB_---0LB")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_1330_02 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RC_0LD0LE_0RA0LF_1LE1RE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LC_0RD0RE_0LA0RF_1RE1LE_1LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat C D D (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=11 *)
Lemma bec7_1330_03 : ~halts (TM_from_str "1RB1RG_1RC0RE_0RD1RC_1LE1RA_1LF1LF_0RD0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LE_0LD1LC_1RE1LA_1RF1RF_0LD0RF_0LB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C F F [1] [0] [1;1] [1;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1330_04 : ~halts (TM_from_str "1RB1RG_1RC0RG_0LD---_0LD0LE_1RA1RF_1LD0RF_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LG_0RD---_0RD0RE_1LA1LF_1RD0LF_1RE1LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat F D D [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=01 *)
Lemma bec7_1330_05 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RB_1RF0LE_0LD1LE_0RC1RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LB_1LF0RE_0RD1RE_0LC1LA_0RD---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E E (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.
