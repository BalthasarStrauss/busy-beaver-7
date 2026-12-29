(* RRBA7_3627.v — 1 machine-checked BB(7) RRBA proofs (shard 3627) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3627_00 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RD0LC_0LE0RA_1RF1LC_1RA1LF_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
