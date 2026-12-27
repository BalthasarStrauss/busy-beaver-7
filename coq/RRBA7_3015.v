(* RRBA7_3015.v — 1 machine-checked BB(7) RRBA proofs (shard 3015) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3015_00 : ~halts (TM_from_str "1RB1RG_0RC1RD_1RD1LF_1LE1RE_1RB0LC_0RA1LE_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
