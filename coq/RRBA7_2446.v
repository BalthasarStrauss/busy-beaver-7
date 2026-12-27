(* RRBA7_2446.v — 1 machine-checked BB(7) RRBA proofs (shard 2446) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2446_00 : ~halts (TM_from_str "1RB1RG_1RC0RB_0LD1LE_0RA1LE_0LF1LF_1RA0LD_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
