(* RRBA7_1681.v — 1 machine-checked BB(7) RRBA proofs (shard 1681) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1681_00 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1RE_1LA1RB_0RD0RF_0LE0RG_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
