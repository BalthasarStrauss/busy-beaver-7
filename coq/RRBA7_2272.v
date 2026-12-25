(* RRBA7_2272.v — 1 machine-checked BB(7) RRBA proofs (shard 2272) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2272_00 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1LG_1RE0RD_0LE0LF_0LA1LG_1LB1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
