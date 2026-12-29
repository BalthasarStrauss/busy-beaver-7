(* RRBA7_078.v — 1 machine-checked BB(7) RRBA proofs (shard 78) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_078_00 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD0LC_1RE0RB_1RA0RC_0LA0RG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
