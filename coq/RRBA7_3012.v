(* RRBA7_3012.v — 1 machine-checked BB(7) RRBA proofs (shard 3012) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3012_00 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD1RG_1LB1RB_1LF1LF_0RA0LB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
