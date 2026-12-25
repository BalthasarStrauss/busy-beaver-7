(* RRBA7_2265.v — 1 machine-checked BB(7) RRBA proofs (shard 2265) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2265_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1LD_1LB1LE_0LF0LB_0LB1LG_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
