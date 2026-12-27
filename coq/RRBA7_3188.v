(* RRBA7_3188.v — 1 machine-checked BB(7) RRBA proofs (shard 3188) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3188_00 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD1LD_1RB1LB_1RA0RF_0LB0LE_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
