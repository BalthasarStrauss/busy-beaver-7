(* RRBA7_3573.v — 1 machine-checked BB(7) RRBA proofs (shard 3573) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3573_00 : ~halts (TM_from_str "1RB0RB_0RC1RF_0RD1LG_0LE1RA_1LF---_0LC0LG_1RD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
