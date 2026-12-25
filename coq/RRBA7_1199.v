(* RRBA7_1199.v — 1 machine-checked BB(7) RRBA proofs (shard 1199) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1199_00 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1RD_1LE0RB_1LF1LD_1RE0LG_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
