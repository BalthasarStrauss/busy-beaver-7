(* RRBA7_3008.v — 1 machine-checked BB(7) RRBA proofs (shard 3008) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3008_00 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD1RG_1RA0LF_0LD0RA_0RB1LE_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
