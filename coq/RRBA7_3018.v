(* RRBA7_3018.v — 1 machine-checked BB(7) RRBA proofs (shard 3018) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3018_00 : ~halts (TM_from_str "1RB---_1LC0RC_1RF1RD_1RC0LE_0RA1LD_0LF1RG_1LE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
