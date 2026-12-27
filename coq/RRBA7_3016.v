(* RRBA7_3016.v — 1 machine-checked BB(7) RRBA proofs (shard 3016) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3016_00 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RB1LD_1RE0LC_1RA1RD_---0RE_1LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
