(* RRBA7_1716.v — 1 machine-checked BB(7) RRBA proofs (shard 1716) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1716_00 : ~halts (TM_from_str "1RB0LD_1LC0LA_0LG1RD_1RE1LA_0RE1RF_0RG---_1LG0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
