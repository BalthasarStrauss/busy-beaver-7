(* RRBA7_2355.v — 1 machine-checked BB(7) RRBA proofs (shard 2355) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2355_00 : ~halts (TM_from_str "1RB0LE_1RC0LE_0LD0RF_0LG0LE_1LC1LB_1RA1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
