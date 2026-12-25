(* RRBA7_1354.v — 1 machine-checked BB(7) RRBA proofs (shard 1354) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1354_00 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD1RD_1LE1RG_1LA0LE_0RD0RB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
