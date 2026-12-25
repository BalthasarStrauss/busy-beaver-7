(* RRBA7_1702.v — 1 machine-checked BB(7) RRBA proofs (shard 1702) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1702_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LF_0RB1LG_1RB1RE_0RF0LA_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
