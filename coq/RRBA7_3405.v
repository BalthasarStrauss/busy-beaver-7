(* RRBA7_3405.v — 1 machine-checked BB(7) RRBA proofs (shard 3405) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_3405_00 : ~halts (TM_from_str "1RB1RG_1LC0LA_1LA0LD_1LE---_1LF0LE_0LC0RA_0RF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
