(* RRBA7_1203.v — 1 machine-checked BB(7) RRBA proofs (shard 1203) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1203_00 : ~halts (TM_from_str "1RB1LG_1RC1RA_0RD1RD_1LE0RB_1LF1LA_---0LE_0RC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
