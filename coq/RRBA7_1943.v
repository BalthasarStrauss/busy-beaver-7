(* RRBA7_1943.v — 1 machine-checked BB(7) RRBA proofs (shard 1943) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1943_00 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD0LF_0RE1LD_0RB1RE_1LA1RD_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
