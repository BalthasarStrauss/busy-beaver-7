(* RRBA7_1076.v — 1 machine-checked BB(7) RRBA proofs (shard 1076) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1076_00 : ~halts (TM_from_str "1RB0LF_1RC1RF_1RD0RB_1LE0LC_1RG0LA_1LD1RE_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
