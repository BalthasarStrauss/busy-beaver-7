(* BEC7_1130.v — 1 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 1130) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=1000 bsz=0 qL=- d1=0100 *)
Lemma bec7_1130_00 : ~halts (TM_from_str "1RB1RG_1RC1RD_0LB0LA_1LE---_1LF0LE_1RA0RG_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LD_0RB0RA_1RE---_1RF0RE_1LA0LG_0LF0RD")). check_mirror_id7_bec. solve_becpos7_vm 1000%N 0%nat B E (@nil Sym) (@nil Sym) [1;0;0;0] [0;1;0;0] [1;1;0;1] [0;1] 5000%N. Qed.
