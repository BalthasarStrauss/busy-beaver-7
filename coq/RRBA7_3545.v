(* RRBA7_3545.v — 1 machine-checked BB(7) RRBA proofs (shard 3545) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3545_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LF1LE_1LB0LA_1RG---_1LC1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
