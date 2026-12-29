(* RRBA7_224.v — 1 machine-checked BB(7) RRBA proofs (shard 224) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_224_00 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD0RB_1RA0LD_0RF1RC_1RG---_1RA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
