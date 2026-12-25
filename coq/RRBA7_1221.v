(* RRBA7_1221.v — 1 machine-checked BB(7) RRBA proofs (shard 1221) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1221_00 : ~halts (TM_from_str "1RB---_1LC0RE_0RA1LD_1RE0LC_1RF1RD_1RA1RG_1LC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
