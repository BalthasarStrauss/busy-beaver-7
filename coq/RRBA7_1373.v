(* RRBA7_1373.v — 1 machine-checked BB(7) RRBA proofs (shard 1373) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1373_00 : ~halts (TM_from_str "1RB1RF_0RC1RG_1RD0RA_1LE1RG_1LA0LE_---0LG_1RC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
