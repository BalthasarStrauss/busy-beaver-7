(* RRBA7_1013.v — 1 machine-checked BB(7) RRBA proofs (shard 1013) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1013_00 : ~halts (TM_from_str "1RB1LE_0LB1LC_1LD0RF_1RE0LA_1RC0LA_1RD1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
