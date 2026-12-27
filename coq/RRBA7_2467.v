(* RRBA7_2467.v — 1 machine-checked BB(7) RRBA proofs (shard 2467) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2467_00 : ~halts (TM_from_str "1RB0RB_1RC1RE_1RD0LG_1LE1LC_1RA0LF_---0LG_1LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
