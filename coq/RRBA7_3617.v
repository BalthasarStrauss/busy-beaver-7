(* RRBA7_3617.v — 1 machine-checked BB(7) RRBA proofs (shard 3617) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3617_00 : ~halts (TM_from_str "1RB0LC_0RC1LD_1LD0RA_1LE0LF_1RB0RF_0LG0LC_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
