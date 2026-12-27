(* RRBA7_3212.v — 1 machine-checked BB(7) RRBA proofs (shard 3212) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3212_00 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD0RA_0RB1LE_1RF0LD_1RA0LA_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
