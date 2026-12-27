(* RRBA7_3387.v — 1 machine-checked BB(7) RRBA proofs (shard 3387) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3387_00 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1LC_1LE0RC_1LF0LE_1RA1LE_1RA0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
