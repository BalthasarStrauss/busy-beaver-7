(* RRBA7_1705.v — 1 machine-checked BB(7) RRBA proofs (shard 1705) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1705_00 : ~halts (TM_from_str "1RB0LG_1RC0LG_0RD1RG_1LE0RD_0LF---_1LB0LA_0RB0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
