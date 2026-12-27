(* BEC7_1960.v — 2 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1960) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=0 d1=01 *)
Lemma bec7_1960_00 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0RB_1LF0LE_0LD1LC_1LA1RA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0LB_1RF0RE_0RD1RC_1RA1LA_---1LC")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=1000 bsz=3 qL=1 d1=1 *)
Lemma bec7_1960_01 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1RC_0LE0LD_1RF1LD_0RA1LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD1LC_0RE0RD_1LF1RD_0LA1RD_0LF---")). check_mirror_id7_bec. solve_bec7_vm 1000%N 3%nat C D D [1] [0] [1] [1] 5000%N. Qed.
