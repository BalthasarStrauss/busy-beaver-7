(* RRBA7_1545.v — 1 machine-checked BB(7) RRBA proofs (shard 1545) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1545_00 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RD0LC_1LE0RD_0RC1LA_1RG0RB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
