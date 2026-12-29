(* RRBA7_3721.v — 1 machine-checked BB(7) RRBA proofs (shard 3721) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3721_00 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LD0RE_1LA0LC_0RB---_0RG1RD_1LG0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
