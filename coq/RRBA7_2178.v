(* RRBA7_2178.v — 1 machine-checked BB(7) RRBA proofs (shard 2178) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2178_00 : ~halts (TM_from_str "1RB0RF_1LC1LE_0LE1LD_1LB---_1RA0RF_0LB1RG_0LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
