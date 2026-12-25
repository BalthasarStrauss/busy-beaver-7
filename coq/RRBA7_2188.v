(* RRBA7_2188.v — 1 machine-checked BB(7) RRBA proofs (shard 2188) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2188_00 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LD0RE_1RG1LE_1RA0LF_0RD1LE_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
