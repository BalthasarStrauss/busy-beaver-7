(* RRBA7_153.v — 1 machine-checked BB(7) RRBA proofs (shard 153) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k6_n1_l1_10k mir=False *)
Lemma rrba_153_00 : ~halts (TM_from_str "1RB0LA_1RC1LB_0LD0RG_1RF1LE_---1LF_1LC0LF_1RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (0%nat, 16%nat) 1%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
