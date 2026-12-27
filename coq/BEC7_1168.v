(* BEC7_1168.v — 4 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1168) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=1 d1=1 *)
Lemma bec7_1168_00 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LD0LC_1RE1LD_1LD0RF_0RA1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_0RD0RC_1LE1RD_1RD0LF_0LA1LF_1RC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B C C [1] [0] [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=- d1=1 *)
Lemma bec7_1168_01 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RD0LC_0LE0RF_0RC1LD_0RA1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1LD0RC_0RE0LF_0LC1RD_0LA1RE_0LA---")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat B C C (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=1 *)
Lemma bec7_1168_02 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RF1RD_1LE0RD_0LE0LC_0RB1RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LB_1LF1LD_1RE0LD_0RE0RC_0LB1LA_0RB---")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat D E E [0] [0] [1] [0] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=2 qL=1 d1=1 *)
Lemma bec7_1168_03 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1RC_1LE0LD_0RB0RD_0RG---_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD1LC_1RE0RD_0LB0LD_0LG---_1RC0LA")). check_mirror_id7_bec. solve_bec7_vm 500%N 2%nat C D D [1] [0] [1] [1] 5000%N. Qed.
