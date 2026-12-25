(* RRBA7_2187.v — 1 machine-checked BB(7) RRBA proofs (shard 2187) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2187_00 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD1RE_---0LC_1LF0RF_1RG1LA_0LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
