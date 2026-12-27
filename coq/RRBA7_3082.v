(* RRBA7_3082.v — 1 machine-checked BB(7) RRBA proofs (shard 3082) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3082_00 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1LE_1LF1LB_1RA1RF_1RE0RE_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
