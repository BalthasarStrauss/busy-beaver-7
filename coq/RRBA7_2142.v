(* RRBA7_2142.v — 1 machine-checked BB(7) RRBA proofs (shard 2142) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2142_00 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1LB_1RA1RB_0LC1LG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
