(* RRBA7_994.v — 1 machine-checked BB(7) RRBA proofs (shard 994) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_994_00 : ~halts (TM_from_str "1RB1RF_0RC1LE_1LB1RD_1LB0RG_1RF0LB_1RC1RE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
