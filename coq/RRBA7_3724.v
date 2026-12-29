(* RRBA7_3724.v — 1 machine-checked BB(7) RRBA proofs (shard 3724) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3724_00 : ~halts (TM_from_str "1RB0LC_1LC0LE_1LA1RD_0RC0RB_1LF1RA_---1LG_0LB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
