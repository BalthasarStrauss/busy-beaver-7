(* RRBA7_2246.v — 1 machine-checked BB(7) RRBA proofs (shard 2246) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2246_00 : ~halts (TM_from_str "1RB1RD_0RC1LE_1LD1RG_1LE1RE_1RA0LF_1LD1LB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
