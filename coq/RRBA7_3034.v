(* RRBA7_3034.v — 1 machine-checked BB(7) RRBA proofs (shard 3034) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3034_00 : ~halts (TM_from_str "1RB1RD_0LC1RF_0RF1LD_1RA0LE_0RF1RB_1LC1RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
