(* RRBA7_3099.v — 1 machine-checked BB(7) RRBA proofs (shard 3099) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3099_00 : ~halts (TM_from_str "1RB0RE_1LC---_0RG0RD_0LB1LE_1LF1RF_1RG0LC_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
