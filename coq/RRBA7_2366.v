(* RRBA7_2366.v — 1 machine-checked BB(7) RRBA proofs (shard 2366) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2366_00 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD1RA_1LB0LE_0RF1LB_1RG---_0RD0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
