(* RRBA7_1622.v — 1 machine-checked BB(7) RRBA proofs (shard 1622) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1622_00 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD1LB_1LE0RA_1LF0RA_1RD0LG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
