(* RRBA7_1666.v — 1 machine-checked BB(7) RRBA proofs (shard 1666) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1666_00 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RB0LD_0LC1LG_1RA0RG_---0RE_0LD1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
