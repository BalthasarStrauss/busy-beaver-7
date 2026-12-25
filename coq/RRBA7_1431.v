(* RRBA7_1431.v — 1 machine-checked BB(7) RRBA proofs (shard 1431) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1431_00 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RA_1LE1RD_1RC0LF_1LC1LF_0RE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
