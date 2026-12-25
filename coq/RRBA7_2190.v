(* RRBA7_2190.v — 1 machine-checked BB(7) RRBA proofs (shard 2190) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2190_00 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LA1LD_1RB0RF_1LF0RB_1LC1LE_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
