(* RRBA7_1186.v — 1 machine-checked BB(7) RRBA proofs (shard 1186) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1186_00 : ~halts (TM_from_str "1RB1LD_1RC1LF_1LA0RE_0LE0RD_0RB1LF_0LA0LG_---0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
