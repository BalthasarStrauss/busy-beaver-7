(* RRBA7_1906.v — 1 machine-checked BB(7) RRBA proofs (shard 1906) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1906_00 : ~halts (TM_from_str "1RB---_1RC0RA_0LD0RB_0LE1LD_0LF0LG_0RA1LE_0RD1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
