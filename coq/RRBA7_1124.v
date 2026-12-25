(* RRBA7_1124.v — 1 machine-checked BB(7) RRBA proofs (shard 1124) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1124_00 : ~halts (TM_from_str "1RB1RE_0RC0RD_0LD---_1LE0RB_1RA0LF_1LG1LG_0LE1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
