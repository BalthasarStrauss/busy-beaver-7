(* RRBA7_1752.v — 1 machine-checked BB(7) RRBA proofs (shard 1752) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1752_00 : ~halts (TM_from_str "1RB0LF_0RC0RB_1RD0LG_1LE1RA_0LA1LE_1RD0LC_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
