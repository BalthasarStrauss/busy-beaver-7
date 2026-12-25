(* RRBA7_2002.v — 1 machine-checked BB(7) RRBA proofs (shard 2002) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2002_00 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0RB_0LD0LE_1RF1RC_0LF1RA_1RE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
