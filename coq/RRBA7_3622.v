(* RRBA7_3622.v — 1 machine-checked BB(7) RRBA proofs (shard 3622) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3622_00 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RF_0LA1RG_0LB0RC_0LF0RD_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
