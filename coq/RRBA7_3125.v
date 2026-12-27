(* RRBA7_3125.v — 1 machine-checked BB(7) RRBA proofs (shard 3125) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3125_00 : ~halts (TM_from_str "1RB0LE_1RC0LF_0RD1RG_1LD1RE_0RC1LA_1RA1RF_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
