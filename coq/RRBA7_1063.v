(* RRBA7_1063.v — 1 machine-checked BB(7) RRBA proofs (shard 1063) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1063_00 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RC_0LC0LA_0LF0RA_0RG0RF_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
