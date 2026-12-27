(* BEC7_533.v — 3 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 533) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=False T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_533_00 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0LE_1LB---_1LF1LB_1RG1LF_1RA0RG") c0.
Proof. solve_bec7_vm 500%N 0%nat F G G (@nil Sym) (@nil Sym) [1] [1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=3 qL=0 d1=01 *)
Lemma bec7_533_01 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RB_0RF0LE_0LD1LE_1RA1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LB_1RD0LB_0LF0RE_0RD1RE_1LA1RG_0LC---")). check_mirror_id7_bec. solve_bec7_vm 500%N 3%nat B E D [0] [0] [0;1] [0;1] 5000%N. Qed.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_533_02 : ~halts (TM_from_str "1RB1RG_1RC1RE_0RD---_1LA1RD_1LF0RE_0LF0LA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LE_0LD---_1RA1LD_1RF0LE_0RF0RA_1RB1RF")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
