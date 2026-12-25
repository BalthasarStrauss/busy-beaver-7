(* RRBA7_2021.v — 1 machine-checked BB(7) RRBA proofs (shard 2021) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2021_00 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_1RE1LD_1RA1RF_0RB0RE_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
