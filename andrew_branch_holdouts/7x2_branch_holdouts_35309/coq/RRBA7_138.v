(* RRBA7_138.v — 1 machine-checked BB(7) RRBA proofs (shard 138) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k6_n1_l1_10k mir=False *)
Lemma rrba_138_00 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_1RF1LC_1RG---_0RC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (0%nat, 16%nat) 1%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
