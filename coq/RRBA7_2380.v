(* RRBA7_2380.v — 1 machine-checked BB(7) RRBA proofs (shard 2380) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2380_00 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LE1LD_1RA0LC_1LF1RF_0RE0RA_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
