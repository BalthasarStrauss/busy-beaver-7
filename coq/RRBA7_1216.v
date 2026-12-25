(* RRBA7_1216.v — 1 machine-checked BB(7) RRBA proofs (shard 1216) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1216_00 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD0LA_1LE---_1RG0LF_1LG1LE_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
