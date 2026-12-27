(* RRBA7_3005.v — 1 machine-checked BB(7) RRBA proofs (shard 3005) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3005_00 : ~halts (TM_from_str "1RB1RD_1LC1RE_0RE1LD_1RA0LC_1LC1RF_1RG0RA_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
