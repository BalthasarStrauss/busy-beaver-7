(* RRBA7_1919.v — 1 machine-checked BB(7) RRBA proofs (shard 1919) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1919_00 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RG_1LA0RE_0RA1RD_0LE1RD_0RA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
