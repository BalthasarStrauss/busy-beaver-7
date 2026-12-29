(* RRBA7_249.v — 1 machine-checked BB(7) RRBA proofs (shard 249) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k6_n1_l1_10k mir=False *)
Lemma rrba_249_00 : ~halts (TM_from_str "1RB---_1LC0RD_0LD0LC_1RE1LG_0RF0LC_1RD1RA_1RF0LG") c0.
Proof. apply (rrba72_loop1_correct _ (0%nat, 16%nat) 1%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
