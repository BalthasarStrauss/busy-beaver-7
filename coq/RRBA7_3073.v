(* RRBA7_3073.v — 1 machine-checked BB(7) RRBA proofs (shard 3073) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3073_00 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RF1LD_1RA0LE_0RC1LD_---0RA_1LE0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
