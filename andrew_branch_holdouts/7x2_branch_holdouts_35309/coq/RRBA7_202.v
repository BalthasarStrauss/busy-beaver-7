(* RRBA7_202.v — 1 machine-checked BB(7) RRBA proofs (shard 202) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_202_00 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LA0LC_1RA0RB_0RF1LC_0RG---_1LC0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
