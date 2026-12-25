(* RRBA7_2075.v — 1 machine-checked BB(7) RRBA proofs (shard 2075) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2075_00 : ~halts (TM_from_str "1RB0RC_0LA1LG_1LD---_1LE0LB_1RF1LC_0LC1RG_1LB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
