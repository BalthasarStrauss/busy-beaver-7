(* RRBA7_1486.v — 1 machine-checked BB(7) RRBA proofs (shard 1486) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1486_00 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD1RD_0RE1LA_1RF1LC_1RG0RB_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
