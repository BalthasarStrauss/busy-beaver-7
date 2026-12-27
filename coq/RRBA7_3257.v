(* RRBA7_3257.v — 1 machine-checked BB(7) RRBA proofs (shard 3257) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3257_00 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD1LB_1RG0LE_---0LF_1LG1LD_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
