(* RRBA7_3141.v — 1 machine-checked BB(7) RRBA proofs (shard 3141) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3141_00 : ~halts (TM_from_str "1RB0RC_0LC0RE_0LD1LC_1LA1LE_1LF0RG_1LD0RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
