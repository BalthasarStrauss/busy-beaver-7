(* RRBA7_1375.v — 1 machine-checked BB(7) RRBA proofs (shard 1375) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1375_00 : ~halts (TM_from_str "1RB0RE_1LB0LC_1RA0LD_1LC1RA_1RF---_0RC0RG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
