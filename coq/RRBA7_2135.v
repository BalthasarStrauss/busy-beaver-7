(* RRBA7_2135.v — 1 machine-checked BB(7) RRBA proofs (shard 2135) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2135_00 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE1RG_1LF0LG_0LC0RF_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
