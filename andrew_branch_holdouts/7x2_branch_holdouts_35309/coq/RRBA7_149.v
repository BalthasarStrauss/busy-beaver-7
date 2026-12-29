(* RRBA7_149.v — 1 machine-checked BB(7) RRBA proofs (shard 149) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k6_n1_l1_10k mir=False *)
Lemma rrba_149_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_1LF1RB_1LG---_0LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (0%nat, 16%nat) 1%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
