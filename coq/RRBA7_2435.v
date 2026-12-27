(* RRBA7_2435.v — 1 machine-checked BB(7) RRBA proofs (shard 2435) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2435_00 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LC0LD_0RA0LE_1LA1LF_1LE1LA_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
