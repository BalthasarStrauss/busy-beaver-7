(* RRBA7_1495.v — 1 machine-checked BB(7) RRBA proofs (shard 1495) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1495_00 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD1LE_1LE---_1LF0LA_1LG0RF_1RB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
