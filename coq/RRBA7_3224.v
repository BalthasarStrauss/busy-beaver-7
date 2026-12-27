(* RRBA7_3224.v — 1 machine-checked BB(7) RRBA proofs (shard 3224) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3224_00 : ~halts (TM_from_str "1RB---_1LC1LC_0RF1LD_1RE0LC_1RG1RD_1RF0RE_1RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
