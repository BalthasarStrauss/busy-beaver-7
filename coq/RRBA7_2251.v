(* RRBA7_2251.v — 1 machine-checked BB(7) RRBA proofs (shard 2251) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2251_00 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RA0LD_0LE1LC_1RF0RD_0RE0RA_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
