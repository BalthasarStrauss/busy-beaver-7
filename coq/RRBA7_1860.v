(* RRBA7_1860.v — 1 machine-checked BB(7) RRBA proofs (shard 1860) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1860_00 : ~halts (TM_from_str "1RB1RC_1RC---_0RD0RC_1RE0LG_1LF1RA_1LD1RF_1LE1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
