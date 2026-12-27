(* RRBA7_3035.v — 1 machine-checked BB(7) RRBA proofs (shard 3035) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3035_00 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD0LF_0LE0RA_0LG0LF_1LD1LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
