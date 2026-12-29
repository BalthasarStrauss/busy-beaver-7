(* RRBA7_3739.v — 1 machine-checked BB(7) RRBA proofs (shard 3739) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3739_00 : ~halts (TM_from_str "1RB1LA_0RC1LD_0LD1RE_1RC0LA_0RF1RD_1RG0RB_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
