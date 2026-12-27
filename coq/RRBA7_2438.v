(* RRBA7_2438.v — 1 machine-checked BB(7) RRBA proofs (shard 2438) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2438_00 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RD0LE_1RF1RC_0RA1LC_1LD0RG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
