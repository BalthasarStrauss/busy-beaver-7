(* RRBA7_3607.v — 1 machine-checked BB(7) RRBA proofs (shard 3607) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3607_00 : ~halts (TM_from_str "1RB---_1LC1LD_0RF0LD_1RE0LC_0RB1RE_1LA0RG_1RA1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
