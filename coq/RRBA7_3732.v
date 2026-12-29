(* RRBA7_3732.v — 1 machine-checked BB(7) RRBA proofs (shard 3732) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3732_00 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD0RB_1LE0LF_0LA1LC_0RD0RC_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
