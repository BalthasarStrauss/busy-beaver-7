(* RRBA7_1799.v — 1 machine-checked BB(7) RRBA proofs (shard 1799) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1799_00 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RB_1LE1LG_0LA1LC_1LF1LD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
