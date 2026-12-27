(* RRBA7_3083.v — 1 machine-checked BB(7) RRBA proofs (shard 3083) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3083_00 : ~halts (TM_from_str "1RB---_0RC0LB_1LD0LG_1RE0LC_1RC1RF_1RD1RG_0RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
