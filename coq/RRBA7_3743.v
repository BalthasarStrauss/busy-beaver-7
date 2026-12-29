(* RRBA7_3743.v — 1 machine-checked BB(7) RRBA proofs (shard 3743) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3743_00 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD1RE_1LG0LC_1LF---_1RG0RD_1RA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
