(* RRBA7_2475.v — 1 machine-checked BB(7) RRBA proofs (shard 2475) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2475_00 : ~halts (TM_from_str "1RB---_1LC0RG_1RA1RD_1LC1LE_0RA1LF_1RG0LE_1RC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
