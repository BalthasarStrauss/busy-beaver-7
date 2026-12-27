(* RRBA7_3037.v — 1 machine-checked BB(7) RRBA proofs (shard 3037) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3037_00 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RA0LD_1LE1LA_1RF0RF_1RC1RE_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
