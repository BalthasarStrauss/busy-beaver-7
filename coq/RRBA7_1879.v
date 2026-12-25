(* RRBA7_1879.v — 1 machine-checked BB(7) RRBA proofs (shard 1879) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1879_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD---_1RB0LE_0LF1LA_0RA1LG_0RA1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
