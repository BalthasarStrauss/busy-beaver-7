(* RRBA7_1033.v — 1 machine-checked BB(7) RRBA proofs (shard 1033) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1033_00 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LD0LC_1RE0RB_1RG1RF_1RD1LA_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
