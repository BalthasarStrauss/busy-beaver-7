(* RRBA7_132.v — 1 machine-checked BB(7) RRBA proofs (shard 132) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k6_n1_l1_10k mir=False *)
Lemma rrba_132_00 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RE0RD_1RG1LB_1LB1RF_1RC0RE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (0%nat, 16%nat) 1%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
