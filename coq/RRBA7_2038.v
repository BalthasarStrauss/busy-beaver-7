(* RRBA7_2038.v — 1 machine-checked BB(7) RRBA proofs (shard 2038) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2038_00 : ~halts (TM_from_str "1RB1LE_0RC0RB_0LD0LF_1RE1LF_1LF1LG_1LA0LD_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
