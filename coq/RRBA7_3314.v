(* RRBA7_3314.v — 1 machine-checked BB(7) RRBA proofs (shard 3314) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3314_00 : ~halts (TM_from_str "1RB1LF_1LC0RF_1RB0LD_1LE0LD_0LB0LA_0LG0RA_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
