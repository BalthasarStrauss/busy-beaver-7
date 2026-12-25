(* RRBA7_1835.v — 1 machine-checked BB(7) RRBA proofs (shard 1835) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1835_00 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD0RE_0LE---_1LA0RE_1RG1LG_0LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
