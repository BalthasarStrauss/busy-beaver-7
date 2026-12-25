(* RRBA7_2203.v — 1 machine-checked BB(7) RRBA proofs (shard 2203) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2203_00 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RD0LC_1LA0RA_1RA1RF_0RG0RB_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
