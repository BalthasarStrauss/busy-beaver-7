(* RRBA7_3717.v — 1 machine-checked BB(7) RRBA proofs (shard 3717) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3717_00 : ~halts (TM_from_str "1RB0LA_0RC---_1LD0RG_1LE1LF_0LF1LC_1RC0RG_0LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
