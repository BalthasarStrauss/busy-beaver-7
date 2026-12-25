(* RRBA7_1196.v — 1 machine-checked BB(7) RRBA proofs (shard 1196) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1196_00 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA1RG_1LE1RA_0RF1LF_1LB0LE_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
