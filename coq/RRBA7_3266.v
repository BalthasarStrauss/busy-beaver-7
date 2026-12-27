(* RRBA7_3266.v — 1 machine-checked BB(7) RRBA proofs (shard 3266) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3266_00 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA---_1LE0LA_0RG1LF_1RA0LE_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
