(* RRBA7_3143.v — 1 machine-checked BB(7) RRBA proofs (shard 3143) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3143_00 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD1RA_1LB---_1LG0LF_0RE1RD_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
