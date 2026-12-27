(* RRBA7_3063.v — 1 machine-checked BB(7) RRBA proofs (shard 3063) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3063_00 : ~halts (TM_from_str "1RB1RB_0LC0RD_1LD1LB_1LE0RA_1LF1LG_1RD1LD_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
