(* RRBA7_2158.v — 1 machine-checked BB(7) RRBA proofs (shard 2158) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2158_00 : ~halts (TM_from_str "1RB0LF_0RC---_0LD1RF_0LE1RD_0RA1LC_0RG0RE_1RD0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
