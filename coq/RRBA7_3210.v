(* RRBA7_3210.v — 1 machine-checked BB(7) RRBA proofs (shard 3210) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3210_00 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD1LE_1RC0RA_1RF0LF_1RA0LC_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
