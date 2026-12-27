(* RRBA7_3318.v — 1 machine-checked BB(7) RRBA proofs (shard 3318) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3318_00 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LE1RD_0RB1RF_0LA0LF_0RD1LC_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
