(* RRBA7_3047.v — 1 machine-checked BB(7) RRBA proofs (shard 3047) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3047_00 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RA_0RA1LE_1RF0LD_0RG1RE_0LB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
