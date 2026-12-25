(* RRBA7_2000.v — 1 machine-checked BB(7) RRBA proofs (shard 2000) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2000_00 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA---_0LE1LD_1RF0LA_0RG0RF_1RB0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
