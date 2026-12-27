(* RRBA7_2521.v — 1 machine-checked BB(7) RRBA proofs (shard 2521) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2521_00 : ~halts (TM_from_str "1RB---_1LC0LE_0RF1LD_1RE0LC_1RF1RD_1RG1RB_1RB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
