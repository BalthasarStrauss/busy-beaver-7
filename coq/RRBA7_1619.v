(* RRBA7_1619.v — 1 machine-checked BB(7) RRBA proofs (shard 1619) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1619_00 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RD0LD_1LE---_1LF1LA_1RF1LE_0RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
