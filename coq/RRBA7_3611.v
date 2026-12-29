(* RRBA7_3611.v — 1 machine-checked BB(7) RRBA proofs (shard 3611) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3611_00 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LB1RF_---1RE_1LC0LE_1RA1LF_0RB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
