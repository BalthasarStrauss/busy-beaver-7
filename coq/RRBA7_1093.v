(* RRBA7_1093.v — 1 machine-checked BB(7) RRBA proofs (shard 1093) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1093_00 : ~halts (TM_from_str "1RB1RF_0RC0LF_1LD---_0RE1LF_1RG1LC_1RA0LD_1RC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
