(* RRBA7_3101.v — 1 machine-checked BB(7) RRBA proofs (shard 3101) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3101_00 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LD1RG_0LE1LF_1RA0LD_0LA0LE_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
