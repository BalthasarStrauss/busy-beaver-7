(* RRBA7_130.v — 1 machine-checked BB(7) RRBA proofs (shard 130) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k6_n1_l1_10k mir=False *)
Lemma rrba_130_00 : ~halts (TM_from_str "1RB1RF_1LC1RG_1LD0LC_1RE0RA_---0RC_0LB0LE_1RA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (0%nat, 16%nat) 1%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
