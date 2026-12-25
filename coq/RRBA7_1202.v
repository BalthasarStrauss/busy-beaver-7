(* RRBA7_1202.v — 1 machine-checked BB(7) RRBA proofs (shard 1202) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1202_00 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LD1RG_1RD0LE_---1LA_1RB0LG_0RF1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
