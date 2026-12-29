(* RRBA7_3547.v — 1 machine-checked BB(7) RRBA proofs (shard 3547) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3547_00 : ~halts (TM_from_str "1RB---_0RC1RF_0LD1RG_1LE0RB_0RF1LE_1LG0LA_0RD0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
