(* RRBA7_2469.v — 1 machine-checked BB(7) RRBA proofs (shard 2469) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2469_00 : ~halts (TM_from_str "1RB1RD_0LC1RG_---1LD_1RA0LE_0RF1RB_1RF0RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
