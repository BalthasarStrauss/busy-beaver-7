(* RRBA7_3029.v — 1 machine-checked BB(7) RRBA proofs (shard 3029) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3029_00 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD0RG_0LE1LA_1LF1RF_0RE0RB_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
