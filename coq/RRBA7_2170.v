(* RRBA7_2170.v — 1 machine-checked BB(7) RRBA proofs (shard 2170) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2170_00 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LD1LC_0RA0LF_0LC1RG_0RE0RG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
