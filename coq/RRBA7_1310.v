(* RRBA7_1310.v — 1 machine-checked BB(7) RRBA proofs (shard 1310) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_1310_00 : ~halts (TM_from_str "1RB1RC_1LA1RE_1LG0LD_0LE1LD_1RA0RF_0RC0RB_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
