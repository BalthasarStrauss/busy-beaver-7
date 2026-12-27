(* RRBA7_2894.v — 1 machine-checked BB(7) RRBA proofs (shard 2894) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2894_00 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD1LG_0LE0RA_1RA0LC_0LD---_1RE0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
