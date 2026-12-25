(* RRBA7_1072.v — 1 machine-checked BB(7) RRBA proofs (shard 1072) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1072_00 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LG_0LE0RF_0LF1LF_1LC1RB_0LE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
