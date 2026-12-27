(* RRBA7_3017.v — 1 machine-checked BB(7) RRBA proofs (shard 3017) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3017_00 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1LD_0RB1LE_1RA0LC_0RG---_1LE1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
