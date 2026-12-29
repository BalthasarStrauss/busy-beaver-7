(* RRBA7_154.v — 1 machine-checked BB(7) RRBA proofs (shard 154) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k6_n1_l1_10k mir=False *)
Lemma rrba_154_00 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD1RG_1LE0RC_1LB1RE_1LD1LF_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (0%nat, 16%nat) 1%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
