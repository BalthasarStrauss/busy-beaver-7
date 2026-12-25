(* RRBA7_2297.v — 1 machine-checked BB(7) RRBA proofs (shard 2297) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2297_00 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LC0LD_1RE1LD_0RA1RF_0RG0RE_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
