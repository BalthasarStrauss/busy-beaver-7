(* RRBA7_4261.v — 1 machine-checked BB(7) RRBA proofs (shard 4261) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4261_00 : ~halts (TM_from_str "1RB0RC_0RC---_1RD0LB_0RE1RE_1LF0LA_1LG0LD_1LB0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
