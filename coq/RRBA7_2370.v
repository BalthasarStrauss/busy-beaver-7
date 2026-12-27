(* RRBA7_2370.v — 1 machine-checked BB(7) RRBA proofs (shard 2370) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2370_00 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD1RA_1LB---_1LG1LF_1RG0LE_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
