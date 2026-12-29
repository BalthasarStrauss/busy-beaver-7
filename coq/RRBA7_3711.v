(* RRBA7_3711.v — 1 machine-checked BB(7) RRBA proofs (shard 3711) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3711_00 : ~halts (TM_from_str "1RB1RF_0RC1RD_1RD1RG_1LE0RA_1LC1LF_1RA0LE_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
