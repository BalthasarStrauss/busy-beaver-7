(* RRBA7_3079.v — 1 machine-checked BB(7) RRBA proofs (shard 3079) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3079_00 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RE0LD_1LE1LG_1LF0RA_1LC0RA_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
