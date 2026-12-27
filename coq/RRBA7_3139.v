(* RRBA7_3139.v — 1 machine-checked BB(7) RRBA proofs (shard 3139) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3139_00 : ~halts (TM_from_str "1RB0RB_1RC1RD_1LD---_1RA0LE_1RE1LF_0RG0LD_1RD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
