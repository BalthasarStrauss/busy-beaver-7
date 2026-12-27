(* RRBA7_3156.v — 1 machine-checked BB(7) RRBA proofs (shard 3156) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3156_00 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD1RA_1LE0LG_0RG0LA_---1LE_0RC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
