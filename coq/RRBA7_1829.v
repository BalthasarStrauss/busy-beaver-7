(* RRBA7_1829.v — 1 machine-checked BB(7) RRBA proofs (shard 1829) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1829_00 : ~halts (TM_from_str "1RB0LF_1LC1RF_0RA0LD_1LE---_1LA1RE_1LG0LB_0LC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
