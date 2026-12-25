(* RRBA7_1740.v — 1 machine-checked BB(7) RRBA proofs (shard 1740) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1740_00 : ~halts (TM_from_str "1RB---_1LC0LD_1RD1LC_1RB1RE_1RA1RF_1LG0RD_1RE0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
