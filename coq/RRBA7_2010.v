(* RRBA7_2010.v — 1 machine-checked BB(7) RRBA proofs (shard 2010) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2010_00 : ~halts (TM_from_str "1RB0RG_1RC1LB_1LD0RB_1LE0LD_0LF1LD_0RG---_1RA0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
