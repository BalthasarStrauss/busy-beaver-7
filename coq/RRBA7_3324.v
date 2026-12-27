(* RRBA7_3324.v — 1 machine-checked BB(7) RRBA proofs (shard 3324) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3324_00 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LE_1LA0LD_1RF1RA_0RA0RG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
