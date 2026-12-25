(* RRBA7_2180.v — 1 machine-checked BB(7) RRBA proofs (shard 2180) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2180_00 : ~halts (TM_from_str "1RB0RB_1RC1RG_0LD1LA_0RB1LE_---0LF_1LC1LG_1LF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
