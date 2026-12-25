(* RRBA7_2079.v — 1 machine-checked BB(7) RRBA proofs (shard 2079) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2079_00 : ~halts (TM_from_str "1RB0LG_0LC1RD_1LF1LA_1LE0RB_1LC1LD_1LA0LE_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
