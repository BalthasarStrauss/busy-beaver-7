(* RRBA7_3596.v — 1 machine-checked BB(7) RRBA proofs (shard 3596) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3596_00 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD---_1LE0LD_0LF1LA_1RD0RC_0RF1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
