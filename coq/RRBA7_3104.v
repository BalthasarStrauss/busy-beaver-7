(* RRBA7_3104.v — 1 machine-checked BB(7) RRBA proofs (shard 3104) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3104_00 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LD0LE_1LE0RB_1LF1LD_0LG1LA_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
