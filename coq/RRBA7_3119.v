(* RRBA7_3119.v — 1 machine-checked BB(7) RRBA proofs (shard 3119) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3119_00 : ~halts (TM_from_str "1RB1RD_0LC0RF_1LD0RB_1RA0LE_0RA1LD_1LC1RG_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
