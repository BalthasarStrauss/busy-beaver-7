(* RRBA7_2058.v — 1 machine-checked BB(7) RRBA proofs (shard 2058) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2058_00 : ~halts (TM_from_str "1RB1RF_1LC0LC_1LG1LD_0LE0LA_0RF0RG_1LB0LE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
