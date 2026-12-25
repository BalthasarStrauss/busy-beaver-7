(* RRBA7_1616.v — 1 machine-checked BB(7) RRBA proofs (shard 1616) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1616_00 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LA1LD_0RB1LG_---1RD_0LD1RB_1LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
