(* RRBA7_244.v — 1 machine-checked BB(7) RRBA proofs (shard 244) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k6_n1_l1_10k mir=False *)
Lemma rrba_244_00 : ~halts (TM_from_str "1RB1LE_0LC1LF_1RD0LB_1LE0RD_1LB1RE_0LG1LC_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (0%nat, 16%nat) 1%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
