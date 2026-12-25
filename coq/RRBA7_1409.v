(* RRBA7_1409.v — 1 machine-checked BB(7) RRBA proofs (shard 1409) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1409_00 : ~halts (TM_from_str "1RB0LE_1RC1LD_1LD1RF_0RD0LA_1LA1RD_0RC0RG_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
