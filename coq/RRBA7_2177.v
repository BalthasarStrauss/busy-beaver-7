(* RRBA7_2177.v — 1 machine-checked BB(7) RRBA proofs (shard 2177) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2177_00 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LD_1LE1LF_1RD1LA_1LD0RG_0LB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
