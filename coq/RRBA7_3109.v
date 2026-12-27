(* RRBA7_3109.v — 1 machine-checked BB(7) RRBA proofs (shard 3109) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3109_00 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RE0LD_0RA1LC_1RF1RC_1LE1RG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
