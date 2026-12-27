(* RRBA7_3044.v — 1 machine-checked BB(7) RRBA proofs (shard 3044) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3044_00 : ~halts (TM_from_str "1RB---_1LC0RF_1RF0LD_1LE1LC_1RB1RG_1RE1RC_1LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
