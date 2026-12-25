(* RRBA7_2076.v — 1 machine-checked BB(7) RRBA proofs (shard 2076) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2076_00 : ~halts (TM_from_str "1RB1RB_0RC1RD_1RD---_1LE0RG_0LA1LF_1RG0LE_1RB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
