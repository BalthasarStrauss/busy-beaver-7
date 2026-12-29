(* RRBA7_219.v — 1 machine-checked BB(7) RRBA proofs (shard 219) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k6_n1_l1_10k mir=False *)
Lemma rrba_219_00 : ~halts (TM_from_str "1RB0LD_1LC0RB_1LD1RC_0LA1LE_0LF1LA_0LG---_0LD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (0%nat, 16%nat) 1%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
