(* RRBA7_3189.v — 1 machine-checked BB(7) RRBA proofs (shard 3189) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3189_00 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RA1LD_1RE0LC_1RA1RD_1LC---_1LC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
