(* RRBA7_3208.v — 1 machine-checked BB(7) RRBA proofs (shard 3208) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3208_00 : ~halts (TM_from_str "1RB1RB_0LC1RD_1LF1LA_1LE0RB_1LC1LD_1LG0LE_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
