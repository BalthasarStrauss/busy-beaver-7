(* RRBA7_3170.v — 1 machine-checked BB(7) RRBA proofs (shard 3170) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3170_00 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD1RG_1RC1RE_1RD0LF_0RA1LE_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
