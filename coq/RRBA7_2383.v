(* RRBA7_2383.v — 1 machine-checked BB(7) RRBA proofs (shard 2383) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2383_00 : ~halts (TM_from_str "1RB1LE_0RC1LE_1RD0RE_1LA0LF_1LD0LA_0RB1LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
