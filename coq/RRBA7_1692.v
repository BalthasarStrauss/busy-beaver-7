(* RRBA7_1692.v — 1 machine-checked BB(7) RRBA proofs (shard 1692) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1692_00 : ~halts (TM_from_str "1RB0RF_1LC0LG_---0LD_0RD1LE_1RA0LB_1LB1RG_1RE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
