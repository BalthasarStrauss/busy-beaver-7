(* RRBA7_1232.v — 1 machine-checked BB(7) RRBA proofs (shard 1232) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1232_00 : ~halts (TM_from_str "1RB1RG_0RC0LE_0RD1LF_1LE1RA_1LA1LC_1RD0LB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
