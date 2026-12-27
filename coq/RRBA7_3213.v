(* RRBA7_3213.v — 1 machine-checked BB(7) RRBA proofs (shard 3213) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3213_00 : ~halts (TM_from_str "1RB1RF_0LC1RF_1LC0LD_1LE1LF_1RD1LG_1LD0RB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
