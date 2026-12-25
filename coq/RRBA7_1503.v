(* RRBA7_1503.v — 1 machine-checked BB(7) RRBA proofs (shard 1503) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1503_00 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD0RF_1RA0LD_1RG1RF_1LD0RB_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
