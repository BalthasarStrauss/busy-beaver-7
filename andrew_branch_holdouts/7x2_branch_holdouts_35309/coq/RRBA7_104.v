(* RRBA7_104.v — 1 machine-checked BB(7) RRBA proofs (shard 104) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_104_00 : ~halts (TM_from_str "1RB---_1LC0RD_1RE0RD_1RA1LB_1LG1RF_1RC0RE_1LC0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
