(* RRBA7_3323.v — 1 machine-checked BB(7) RRBA proofs (shard 3323) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3323_00 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0RE_1RE0LD_0RF1RB_0LC1RG_0RC1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
