(* BEC7_2134.v — 1 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2134) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC mir=True T0=500 bsz=0 qL=- d1=1 *)
Lemma bec7_2134_00 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RD_1LA1RD_1LF0RE_0LF0LA_------") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LD_1RA1LD_1RF0LE_0RF0RA_------")). check_mirror_id7_bec. solve_bec7_vm 500%N 0%nat E F F (@nil Sym) (@nil Sym) [1] [0] 5000%N. Qed.
