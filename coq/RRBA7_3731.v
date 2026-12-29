(* RRBA7_3731.v — 1 machine-checked BB(7) RRBA proofs (shard 3731) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3731_00 : ~halts (TM_from_str "1RB1LD_1RC1LD_1RD1RA_1LE0LF_---0LA_0RG1RF_1RD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
