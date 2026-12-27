(* RRBA7_3396.v — 1 machine-checked BB(7) RRBA proofs (shard 3396) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3396_00 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD1RF_1LE1RE_1RD0LA_0RB0LE_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
