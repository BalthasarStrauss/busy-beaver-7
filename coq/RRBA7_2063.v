(* RRBA7_2063.v — 1 machine-checked BB(7) RRBA proofs (shard 2063) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2063_00 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LA1LD_0RE0RA_0RA1RF_0RC---_1RA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
