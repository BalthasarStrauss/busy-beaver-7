(* RRBA7_1670.v — 1 machine-checked BB(7) RRBA proofs (shard 1670) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1670_00 : ~halts (TM_from_str "1RB0RA_1LC0RC_1LD0LC_1RA1LE_0RC0LF_0RA0LG_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
