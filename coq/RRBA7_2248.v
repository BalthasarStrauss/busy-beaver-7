(* RRBA7_2248.v — 1 machine-checked BB(7) RRBA proofs (shard 2248) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2248_00 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LC0LD_1LA1LE_1LD0RB_0LG0LE_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
