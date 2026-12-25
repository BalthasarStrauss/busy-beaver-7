(* RRBA7_1448.v — 1 machine-checked BB(7) RRBA proofs (shard 1448) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1448_00 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RA0LD_0RE1LC_1RF0LE_1LD0RA_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
