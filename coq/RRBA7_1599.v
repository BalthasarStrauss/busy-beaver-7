(* RRBA7_1599.v — 1 machine-checked BB(7) RRBA proofs (shard 1599) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1599_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0RD1RE_1LF0LG_1LF1LB_0RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
