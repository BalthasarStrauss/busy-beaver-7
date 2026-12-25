(* RRBA7_2179.v — 1 machine-checked BB(7) RRBA proofs (shard 2179) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2179_00 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1RG_1LA0LE_0RB1LF_0LC0LA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
