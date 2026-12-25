(* RRBA7_995.v — 1 machine-checked BB(7) RRBA proofs (shard 995) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_995_00 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF0LD_0LE0LA_1LC0LE_1RB0RC_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
