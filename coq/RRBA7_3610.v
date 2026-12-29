(* RRBA7_3610.v — 1 machine-checked BB(7) RRBA proofs (shard 3610) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3610_00 : ~halts (TM_from_str "1RB1RE_1LB0LC_1RD0LF_1RA1RG_1RC0RA_1LB0RD_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
