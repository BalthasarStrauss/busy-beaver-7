(* RRBA7_3237.v — 1 machine-checked BB(7) RRBA proofs (shard 3237) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3237_00 : ~halts (TM_from_str "1RB1LB_0LC---_1RD1LD_1LE0RF_0LF1LC_1LC1RG_0LA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
