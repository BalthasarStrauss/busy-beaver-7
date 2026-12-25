(* RRBA7_2098.v — 1 machine-checked BB(7) RRBA proofs (shard 2098) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2098_00 : ~halts (TM_from_str "1RB0RA_0RC1RG_0LD0RA_1RC1LE_1LD0LF_1LC0LE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
