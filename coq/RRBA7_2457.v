(* RRBA7_2457.v — 1 machine-checked BB(7) RRBA proofs (shard 2457) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2457_00 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA---_0RD1LE_1LF0LD_1RF0RB_1RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
