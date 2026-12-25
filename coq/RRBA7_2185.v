(* RRBA7_2185.v — 1 machine-checked BB(7) RRBA proofs (shard 2185) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2185_00 : ~halts (TM_from_str "1RB1RF_0RC1RC_1LD0LD_0RE1LF_1RG0LC_1RA0LD_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
