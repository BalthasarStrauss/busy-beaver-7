(* RRBA7_2269.v — 1 machine-checked BB(7) RRBA proofs (shard 2269) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2269_00 : ~halts (TM_from_str "1RB1LD_0RC0LC_1LD1RE_0LA1LF_0RF1RG_1RA0RB_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
