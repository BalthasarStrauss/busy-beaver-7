(* RRBA7_3316.v — 1 machine-checked BB(7) RRBA proofs (shard 3316) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3316_00 : ~halts (TM_from_str "1RB1LE_1LC0RB_0RF0LD_0LE0LB_0LC---_1RG0RA_1LD1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
