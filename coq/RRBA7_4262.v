(* RRBA7_4262.v — 1 machine-checked BB(7) RRBA proofs (shard 4262) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4262_00 : ~halts (TM_from_str "1RB0RC_1LA1LD_1LE0RD_1RC1RA_0LF0LC_0LG1RC_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
