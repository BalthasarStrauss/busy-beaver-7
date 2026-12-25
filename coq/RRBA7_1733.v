(* RRBA7_1733.v — 1 machine-checked BB(7) RRBA proofs (shard 1733) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1733_00 : ~halts (TM_from_str "1RB0RE_1LC0RB_1LD0LC_1LE1LG_0RF1RB_1LG1RA_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
