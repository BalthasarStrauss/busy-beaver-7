(* RRBA7_1934.v — 1 machine-checked BB(7) RRBA proofs (shard 1934) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1934_00 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD---_1RG0LE_0RG0RF_1LG0LA_0LC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
