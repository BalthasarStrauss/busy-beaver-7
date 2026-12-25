(* RRBA7_1982.v — 1 machine-checked BB(7) RRBA proofs (shard 1982) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1982_00 : ~halts (TM_from_str "1RB1LC_1LA1RB_0RD0LA_1RF0LE_0LD0LG_0RF1LG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
