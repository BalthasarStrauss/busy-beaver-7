(* RRBA7_1010.v — 1 machine-checked BB(7) RRBA proofs (shard 1010) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1010_00 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RG_1LF1RA_0LB1LB_0LA0RE_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
