(* RRBA7_1558.v — 1 machine-checked BB(7) RRBA proofs (shard 1558) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1558_00 : ~halts (TM_from_str "1RB0LG_0RC0LC_1LD1RA_0LE0LD_1LA1LF_0RC1LC_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
