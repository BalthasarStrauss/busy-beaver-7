(* RRBA7_3254.v — 1 machine-checked BB(7) RRBA proofs (shard 3254) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3254_00 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RE1LD_1LB0LC_0RA1LD_0RE1LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
