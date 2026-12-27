(* RRBA7_3025.v — 1 machine-checked BB(7) RRBA proofs (shard 3025) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3025_00 : ~halts (TM_from_str "1RB0LB_0LC1RA_1LE0LD_0RC0RF_1LF---_1RG1LG_0RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
