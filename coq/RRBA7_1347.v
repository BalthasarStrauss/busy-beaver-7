(* RRBA7_1347.v — 1 machine-checked BB(7) RRBA proofs (shard 1347) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1347_00 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RA_0RE0LC_1LF1RD_0LB0LG_1RB1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
