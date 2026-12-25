(* RRBA7_1589.v — 1 machine-checked BB(7) RRBA proofs (shard 1589) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1589_00 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB1RA_0RC0RE_1RF---_0RD1LG_0LF0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
