(* RRBA7_133.v — 1 machine-checked BB(7) RRBA proofs (shard 133) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k6_n1_l1_10k mir=False *)
Lemma rrba_133_00 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LC_1RB1LD_1RA0RB_0RG---_1RD1LG") c0.
Proof. apply (rrba72_loop1_correct _ (0%nat, 16%nat) 1%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
