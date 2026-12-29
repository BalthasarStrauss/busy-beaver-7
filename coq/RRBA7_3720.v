(* RRBA7_3720.v — 1 machine-checked BB(7) RRBA proofs (shard 3720) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3720_00 : ~halts (TM_from_str "1RB1LC_1LC---_0RG1LD_1RE0LA_1RA1RF_1LD1RD_0RF1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
