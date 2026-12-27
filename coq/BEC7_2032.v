(* BEC7_2032.v — 6 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2032) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=- d1=01 *)
Lemma bec7_2032_00 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LC1LB_1LB1LF_1RA---_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_0RC1RB_1RB1RF_1LA---_1LB1LF")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat A D D (@nil Sym) (@nil Sym) [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=1 *)
Lemma bec7_2032_01 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RC_0LE0LD_1RF1LF_0RA0RG_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LC_0RE0RD_1LF1RF_0LA0LG_1LF0RC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2032_02 : ~halts (TM_from_str "1RB1RG_1RC0RF_0RD---_1LE0RD_0LE0LF_1LF1LA_1RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LF_0LD---_1RE0LD_0RE0RF_1RF1RA_1LC0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=False T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_2032_03 : ~halts (TM_from_str "1RB1RG_1RC1LB_0LD0RC_1LG0LE_0RF1LE_---1RG_1RA0LC") c0.
Proof. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2032_04 : ~halts (TM_from_str "1RB1RG_1RC1LE_1RD1LF_1RE---_1LC0RA_0LF0LC_1LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RE_1LD1RF_1LE---_1RC0LA_0RF0RC_1RF0LG")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat G F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=1 d1=10 *)
Lemma bec7_2032_05 : ~halts (TM_from_str "1RB1RG_1RC1RA_0LD0RA_1LE1LE_1LF0LE_0RB1LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_0RD0LA_1RE1RE_1RF0RE_0LB1RF_---0LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E E [1] [0] [1;0] [1;1] 5000%N. Qed.
