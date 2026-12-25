(* RRBA7_1920.v — 1 machine-checked BB(7) RRBA proofs (shard 1920) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1920_00 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LC0RA_0LE0RF_1LF---_0LG1LB_1RG1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
