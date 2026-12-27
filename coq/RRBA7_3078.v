(* RRBA7_3078.v — 1 machine-checked BB(7) RRBA proofs (shard 3078) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3078_00 : ~halts (TM_from_str "1RB1RF_0RC0LF_1LD---_1LE1RG_0RD1LF_1RA0LE_1RD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
