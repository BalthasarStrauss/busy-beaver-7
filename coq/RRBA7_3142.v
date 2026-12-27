(* RRBA7_3142.v — 1 machine-checked BB(7) RRBA proofs (shard 3142) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3142_00 : ~halts (TM_from_str "1RB0RC_1LA1LD_---1RD_1RE0LE_1RF0LB_1RG1RD_0RB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
