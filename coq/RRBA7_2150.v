(* RRBA7_2150.v — 1 machine-checked BB(7) RRBA proofs (shard 2150) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_2150_00 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD0RC_1LE1LA_---1LF_1RD0LF_1RA0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
