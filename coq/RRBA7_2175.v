(* RRBA7_2175.v — 1 machine-checked BB(7) RRBA proofs (shard 2175) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2175_00 : ~halts (TM_from_str "1RB1RE_1LB1RC_1LF1RD_0LE---_1RA0LF_0RG1LE_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
