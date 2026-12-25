(* RRBA7_1466.v — 1 machine-checked BB(7) RRBA proofs (shard 1466) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1466_00 : ~halts (TM_from_str "1RB0LC_0LC1RG_---1LD_0RE1LA_1LF1RF_0RG0LA_1RE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
