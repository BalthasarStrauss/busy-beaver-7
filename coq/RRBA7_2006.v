(* RRBA7_2006.v — 1 machine-checked BB(7) RRBA proofs (shard 2006) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2006_00 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD0RB_1RA0LD_1LF1RC_---1LG_1LE0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
