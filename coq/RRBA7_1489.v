(* RRBA7_1489.v — 1 machine-checked BB(7) RRBA proofs (shard 1489) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1489_00 : ~halts (TM_from_str "1RB1LG_0LC1RG_1LC0LD_1LE1LG_0LF1LA_1RD---_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
